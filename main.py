"""
订餐订单管理系统

运行：
    pip install -r requirements.txt
    python main.py

数据设计：
    每个周目对应 data/<week_name>/week.json。
    原始问卷 CSV 会复制为 data/<week_name>/source_raw.csv，便于追溯。
"""

from __future__ import annotations

import csv
import json
import math
import os
import re
import shutil
import sys
import uuid
from collections import defaultdict
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Optional

from PyQt6.QtCore import Qt, QUrl
from PyQt6.QtGui import QAction, QDesktopServices, QTextOption
from PyQt6.QtWidgets import (
    QApplication,
    QAbstractItemView,
    QCheckBox,
    QComboBox,
    QDialog,
    QDialogButtonBox,
    QDoubleSpinBox,
    QSpinBox,
    QSizePolicy,
    QFileDialog,
    QFormLayout,
    QFrame,
    QGridLayout,
    QGroupBox,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QPlainTextEdit,
    QScrollArea,
    QMessageBox,
    QPushButton,
    QSplitter,
    QStackedWidget,
    QStyle,
    QTabWidget,
    QTableWidget,
    QTableWidgetItem,
    QTreeWidget,
    QTreeWidgetItem,
    QVBoxLayout,
    QWidget,
)


# ------------------------------
# Configuration and utility helpers
# ------------------------------
APP_TITLE = "订餐订单管理系统"
APP_DIR = Path(__file__).resolve().parent
DEFAULT_DATA_DIR = APP_DIR / "data"
APP_CONFIG = APP_DIR / "app_settings.json"
UNIT_PRICE = 13.99
STUDENT_DISCOUNT = 0.90
# Customers may simultaneously be old customers and U of T students.
IDENTITY_OPTIONS = ("老客户", "多大学生")
DAY_ORDER = {"周六": 0, "周日": 1, "周一": 2, "周二": 3, "周三": 4, "周四": 5, "周五": 6}
DAY_NAMES = list(DAY_ORDER)
EPSILON = 1e-8


def now_iso() -> str:
    return datetime.now().isoformat(timespec="seconds")


def safe_float(value: Any, default: float = 0.0) -> float:
    """Convert numeric-looking values to float without raising."""
    if value is None:
        return default
    if isinstance(value, (int, float)):
        try:
            return float(value)
        except (TypeError, ValueError):
            return default
    text = str(value).strip().replace(",", "")
    if not text:
        return default
    match = re.search(r"-?\d+(?:\.\d+)?", text)
    return float(match.group()) if match else default


def is_blank(value: Any) -> bool:
    return value is None or str(value).strip() == ""


def text_or_empty(value: Any) -> str:
    return "" if value is None else str(value).strip()


def money(value: float) -> str:
    return f"${value:,.2f}"


def normalize_identity(value: Any) -> str:
    """Store one or both eligible identity flags in a stable display format."""
    raw = text_or_empty(value)
    selected = [option for option in IDENTITY_OPTIONS if option in raw]
    return "、".join(selected) if selected else "普通身份"


def has_old_customer(identity: Any) -> bool:
    return "老客户" in normalize_identity(identity)


def has_uoft_student(identity: Any) -> bool:
    return "多大学生" in normalize_identity(identity)


def make_identity_selector(parent: QWidget | None = None) -> tuple[QWidget, QCheckBox, QCheckBox]:
    """Create independent status controls so both customer statuses can coexist."""
    container = QWidget(parent)
    layout = QHBoxLayout(container)
    layout.setContentsMargins(0, 0, 0, 0)
    layout.setSpacing(14)
    old_customer = QCheckBox("老客户")
    uoft_student = QCheckBox("多大学生")
    layout.addWidget(old_customer)
    layout.addWidget(uoft_student)
    layout.addStretch(1)
    return container, old_customer, uoft_student


def set_identity_checkboxes(old_customer: QCheckBox, uoft_student: QCheckBox, identity: Any) -> None:
    normalized = normalize_identity(identity)
    old_customer.setChecked("老客户" in normalized)
    uoft_student.setChecked("多大学生" in normalized)


def identity_from_checkboxes(old_customer: QCheckBox, uoft_student: QCheckBox) -> str:
    selected: list[str] = []
    if old_customer.isChecked():
        selected.append("老客户")
    if uoft_student.isChecked():
        selected.append("多大学生")
    return "、".join(selected) if selected else "普通身份"


def normalized_address(address: str) -> str:
    """Keep grouping stable while tolerating harmless formatting differences."""
    return re.sub(r"\s+", " ", address.strip().lower())


def canonical_day(text: str) -> Optional[str]:
    """Extract one Chinese weekday from a raw questionnaire column name."""
    for day in DAY_NAMES:
        if day in text:
            return day
    return None


def normalize_rice(value: Any) -> Optional[str]:
    """Return only a supported rice option. Empty/no-order values become None."""
    raw = text_or_empty(value)
    if not raw:
        return None
    if any(token in raw for token in ("不订", "无需", "不要", "无")):
        return None
    if "杂粮" in raw:
        return "杂粮饭"
    if "白米" in raw or raw == "米饭":
        return "白米饭"
    # A form can evolve. Preserve an unfamiliar, nonblank staple rather than silently dropping it.
    return raw


def parse_quantity(value: Any) -> int:
    """Blank means one order, as specified in the questionnaire."""
    if is_blank(value):
        return 1
    raw = text_or_empty(value)
    match = re.search(r"\d+", raw)
    if match:
        return max(0, int(match.group()))
    chinese = {"一": 1, "二": 2, "两": 2, "三": 3, "四": 4, "五": 5}
    for word, number in chinese.items():
        if word in raw:
            return number
    return 1


def discount_for(identity: Any) -> float:
    return STUDENT_DISCOUNT if has_uoft_student(identity) else 1.0


def shared_delivery_fee_from_legacy_orders(orders: list["Order"]) -> float:
    """Choose a stable client-level delivery fee when opening an old week database.

    Earlier versions allowed each order to store a separate delivery fee. The
    current business rule is one administrator-entered fee per client, applied
    to every order. When upgrading a legacy database without the new client
    field, choose the most frequent historic fee; this preserves the usual
    value for customers whose rows were already consistent. Ties keep the fee
    from the first saved order, making the migration deterministic.
    """
    if not orders:
        return 0.0
    counts: dict[float, int] = {}
    first_index: dict[float, int] = {}
    for index, order in enumerate(orders):
        fee = round(max(0.0, safe_float(order.delivery_fee, 0.0)), 2)
        counts[fee] = counts.get(fee, 0) + 1
        first_index.setdefault(fee, index)
    return min(counts, key=lambda fee: (-counts[fee], first_index[fee]))


def unique_filename_component(name: str) -> str:
    """Week folder names stay portable on Windows/macOS/Linux."""
    cleaned = re.sub(r"[^\w-]", "_", name.strip(), flags=re.UNICODE)
    return cleaned.strip("._")


# ------------------------------
# Domain models required by the specification
# ------------------------------
@dataclass
class Order:
    """One meal portion. A quantity of two in the raw CSV becomes two Order objects."""

    order_id: str
    staple: str
    day: str
    submission_sequence: int
    remarks: str = ""
    delivery_fee: float = 0.0
    is_paid: bool = False
    price: float = UNIT_PRICE

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "Order":
        return cls(
            order_id=str(data.get("order_id") or uuid.uuid4().hex),
            staple=str(data.get("staple", "白米饭")),
            day=str(data.get("day", "")),
            submission_sequence=int(safe_float(data.get("submission_sequence"), 0)),
            remarks=text_or_empty(data.get("remarks")),
            delivery_fee=safe_float(data.get("delivery_fee"), 0.0),
            is_paid=bool(data.get("is_paid", False)),
            price=safe_float(data.get("price"), UNIT_PRICE),
        )


@dataclass
class PaymentRecord:
    """One administrator-entered transfer for a client in the selected week."""

    payment_id: str
    amount: float
    recorded_at: str = field(default_factory=now_iso)
    note: str = ""

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "PaymentRecord":
        return cls(
            payment_id=str(data.get("payment_id") or uuid.uuid4().hex),
            amount=max(0.0, safe_float(data.get("amount"), 0.0)),
            recorded_at=text_or_empty(data.get("recorded_at")) or now_iso(),
            note=text_or_empty(data.get("note")),
        )


@dataclass
class CostRecord:
    """One administrator-entered cost for the selected week."""

    cost_id: str
    amount: float
    recorded_at: str = field(default_factory=now_iso)
    note: str = ""

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "CostRecord":
        return cls(
            cost_id=str(data.get("cost_id") or uuid.uuid4().hex),
            amount=max(0.0, safe_float(data.get("amount"), 0.0)),
            recorded_at=text_or_empty(data.get("recorded_at")) or now_iso(),
            note=text_or_empty(data.get("note")),
        )


@dataclass
class Client:
    """A customer and all of that customer's orders in this selected week."""

    client_id: str
    name: str
    address: str
    orders: list[Order] = field(default_factory=list)
    # The string can be 普通身份、老客户、多大学生, or 老客户、多大学生.
    identity: str = "普通身份"
    payment_method: str = ""
    # One administrator-entered delivery fee per meal portion for this client.
    # recalculate() synchronizes this value to every stored Order.
    delivery_fee: float = 0.0
    amount_due: float = 0.0
    payment_records: list[PaymentRecord] = field(default_factory=list)
    discount: float = 1.0

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "Client":
        identity = normalize_identity(data.get("identity") or "普通身份")
        orders = [Order.from_dict(order) for order in data.get("orders", [])]
        if "delivery_fee" in data and data.get("delivery_fee") not in (None, ""):
            delivery_fee = round(max(0.0, safe_float(data.get("delivery_fee"), 0.0)), 2)
        else:
            # Migrate legacy per-order delivery fees to the new client-level rule.
            delivery_fee = shared_delivery_fee_from_legacy_orders(orders)
        payment_records = [
            PaymentRecord.from_dict(record)
            for record in data.get("payment_records", data.get("payments", []))
            if isinstance(record, dict) and safe_float(record.get("amount"), 0.0) > EPSILON
        ]
        # Databases created by earlier versions only stored a total. Preserve that
        # money as one clearly-labelled historical record during migration; the
        # original per-transfer breakdown cannot be reconstructed retroactively.
        legacy_amount_paid = max(0.0, safe_float(data.get("amount_paid"), 0.0))
        if not payment_records and legacy_amount_paid > EPSILON:
            payment_records.append(
                PaymentRecord(
                    payment_id=uuid.uuid4().hex,
                    amount=legacy_amount_paid,
                    recorded_at=text_or_empty(data.get("updated_at")) or now_iso(),
                    note="旧版本已支付总额（迁移记录）",
                )
            )

        client = cls(
            client_id=str(data.get("client_id") or uuid.uuid4().hex),
            name=str(data.get("name") or "未命名客户"),
            address=str(data.get("address") or ""),
            orders=orders,
            identity=identity,
            payment_method=text_or_empty(data.get("payment_method")),
            delivery_fee=delivery_fee,
            amount_due=safe_float(data.get("amount_due"), 0.0),
            payment_records=payment_records,
            discount=safe_float(data.get("discount"), discount_for(identity)),
        )
        client.recalculate()
        return client

    @property
    def amount_paid(self) -> float:
        """The weekly paid total is always derived from the transfer ledger."""
        return round(sum(record.amount for record in self.payment_records), 2)

    @property
    def balance(self) -> float:
        return max(0.0, self.amount_due - self.amount_paid)

    @property
    def delivery_fee_total(self) -> float:
        return round(self.delivery_fee * len(self.orders), 2)

    def add_payment(self, amount: float, note: str = "") -> PaymentRecord:
        amount = round(amount, 2)
        if amount <= EPSILON:
            raise ValueError("转账金额必须大于 0。")
        record = PaymentRecord(payment_id=uuid.uuid4().hex, amount=amount, note=text_or_empty(note))
        self.payment_records.append(record)
        return record

    def remove_payment(self, payment_id: str) -> Optional[PaymentRecord]:
        for index, record in enumerate(self.payment_records):
            if record.payment_id == payment_id:
                return self.payment_records.pop(index)
        return None

    def recalculate(self) -> None:
        self.identity = normalize_identity(self.identity)
        self.discount = discount_for(self.identity)
        self.delivery_fee = round(max(0.0, safe_float(self.delivery_fee, 0.0)), 2)
        for order in self.orders:
            # The administrator enters this once per client; every meal portion
            # for the client automatically receives the same delivery fee.
            order.delivery_fee = self.delivery_fee
            order.price = round(UNIT_PRICE * self.discount + self.delivery_fee, 2)
        self.amount_due = round(sum(order.price for order in self.orders), 2)
        fully_paid = self.amount_due <= EPSILON or self.amount_paid + EPSILON >= self.amount_due
        for order in self.orders:
            order.is_paid = fully_paid

    def to_dict(self) -> dict[str, Any]:
        self.recalculate()
        return {
            "client_id": self.client_id,
            "name": self.name,
            "address": self.address,
            "orders": [asdict(order) for order in self.orders],
            "identity": self.identity,
            "payment_method": self.payment_method,
            "delivery_fee": self.delivery_fee,
            "amount_due": self.amount_due,
            "amount_paid": self.amount_paid,
            "payment_records": [asdict(record) for record in self.payment_records],
            "discount": self.discount,
        }


@dataclass
class WeekDatabase:
    """JSON-backed weekly database. One imported CSV creates one WeekDatabase file."""

    week_name: str
    clients: list[Client] = field(default_factory=list)
    # Costs belong to the week rather than any one customer, so they remain
    # available whenever the saved week is reopened.
    cost_records: list[CostRecord] = field(default_factory=list)
    source_csv_name: str = ""
    created_at: str = field(default_factory=now_iso)
    updated_at: str = field(default_factory=now_iso)
    schema_version: int = 6

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "WeekDatabase":
        cost_records = [
            CostRecord.from_dict(record)
            for record in data.get("cost_records", data.get("costs", []))
            if isinstance(record, dict) and safe_float(record.get("amount"), 0.0) > EPSILON
        ]
        db = cls(
            week_name=str(data.get("week_name") or "week"),
            clients=[Client.from_dict(client) for client in data.get("clients", [])],
            cost_records=cost_records,
            source_csv_name=text_or_empty(data.get("source_csv_name")),
            created_at=text_or_empty(data.get("created_at")) or now_iso(),
            updated_at=text_or_empty(data.get("updated_at")) or now_iso(),
            schema_version=max(6, int(safe_float(data.get("schema_version"), 1))),
        )
        db.recalculate_all()
        return db

    def recalculate_all(self) -> None:
        for client in self.clients:
            client.recalculate()

    def add_cost(self, amount: float, note: str = "") -> CostRecord:
        amount = round(amount, 2)
        if amount <= EPSILON:
            raise ValueError("成本金额必须大于 0。")
        record = CostRecord(cost_id=uuid.uuid4().hex, amount=amount, note=text_or_empty(note))
        self.cost_records.append(record)
        return record

    def remove_cost(self, cost_id: str) -> Optional[CostRecord]:
        for index, record in enumerate(self.cost_records):
            if record.cost_id == cost_id:
                return self.cost_records.pop(index)
        return None

    def to_dict(self) -> dict[str, Any]:
        self.recalculate_all()
        self.updated_at = now_iso()
        self.schema_version = max(6, self.schema_version)
        return {
            "schema_version": self.schema_version,
            "week_name": self.week_name,
            "source_csv_name": self.source_csv_name,
            "created_at": self.created_at,
            "updated_at": self.updated_at,
            "pricing_rules": {
                "unit_price": UNIT_PRICE,
                "student_discount": STUDENT_DISCOUNT,
                "delivery_fee": "administrator_entered_once_per_client_applied_to_all_orders",
            },
            "clients": [client.to_dict() for client in self.clients],
            "cost_records": [asdict(record) for record in self.cost_records],
        }

    def get_client(self, client_id: str) -> Optional[Client]:
        return next((c for c in self.clients if c.client_id == client_id), None)

    def all_orders(self) -> list[tuple[Client, Order]]:
        rows: list[tuple[Client, Order]] = []
        for client in self.clients:
            rows.extend((client, order) for order in client.orders)
        return rows

    @property
    def total_due(self) -> float:
        self.recalculate_all()
        return round(sum(client.amount_due for client in self.clients), 2)

    @property
    def total_paid(self) -> float:
        return round(sum(client.amount_paid for client in self.clients), 2)

    @property
    def total_cost(self) -> float:
        return round(sum(record.amount for record in self.cost_records), 2)

    @property
    def expected_profit(self) -> float:
        """Expected weekly profit: expected net income minus all recorded costs."""
        return round(self.total_due - self.total_cost, 2)

    @property
    def received_profit(self) -> float:
        """Received weekly profit: received net income minus all recorded costs."""
        return round(self.total_paid - self.total_cost, 2)

    @property
    def profit(self) -> float:
        """Compatibility alias for the expected weekly profit."""
        return self.expected_profit


# ------------------------------
# CSV import and persistent storage
# ------------------------------
def choose_csv_encoding(csv_path: Path) -> str:
    raw = csv_path.read_bytes()
    candidates = ("utf-8-sig", "utf-8", "gb18030", "gbk", "big5")
    for encoding in candidates:
        try:
            raw.decode(encoding)
            return encoding
        except UnicodeDecodeError:
            continue
    return "utf-8-sig"


def read_csv_rows(csv_path: Path) -> tuple[list[str], list[dict[str, str]]]:
    encoding = choose_csv_encoding(csv_path)
    with csv_path.open("r", encoding=encoding, newline="") as file:
        reader = csv.DictReader(file)
        headers = reader.fieldnames or []
        rows = []
        for row in reader:
            # DictReader uses None for a missing cell; normalize it early.
            rows.append({(key or ""): text_or_empty(value) for key, value in row.items()})
    if not headers:
        raise ValueError("CSV 文件没有找到表头。")
    return headers, rows


def find_column(headers: list[str], include_keywords: tuple[str, ...], exclude_keywords: tuple[str, ...] = ()) -> Optional[str]:
    for header in headers:
        compact = header.replace(" ", "")
        if all(keyword in compact for keyword in include_keywords) and not any(
            keyword in compact for keyword in exclude_keywords
        ):
            return header
    return None


def build_meal_column_pairs(headers: list[str]) -> list[tuple[str, Optional[str], str]]:
    """Map dynamic '主食' columns to their matching quantity columns."""
    pairs: list[tuple[str, Optional[str], str]] = []
    for staple_column in headers:
        if "主食" not in staple_column:
            continue
        day = canonical_day(staple_column)
        if not day:
            continue
        prefix = staple_column.split("-主食", 1)[0]
        # Survey platforms vary punctuation; matching by date/day prefix is resilient.
        quantity_column = next(
            (
                header
                for header in headers
                if header != staple_column
                and "多少份" in header
                and (header.startswith(prefix) or canonical_day(header) == day)
            ),
            None,
        )
        pairs.append((staple_column, quantity_column, day))
    # If a survey happens to have duplicate day fields, preserve its original CSV order.
    return pairs


def collect_remarks(row: dict[str, str], headers: list[str]) -> str:
    """Combine explicit remarks and populated delivery-note/prompt fields."""
    notes: list[str] = []
    for header in headers:
        if "备注" not in header and "提示" not in header:
            continue
        value = text_or_empty(row.get(header))
        # Ignore static question text; only CSV cell values reach this branch.
        if value and value not in notes:
            notes.append(value)
    return "\n".join(notes)


def import_csv_to_week(csv_path: Path, week_name: str) -> WeekDatabase:
    headers, rows = read_csv_rows(csv_path)
    name_col = find_column(headers, ("微信昵称",)) or find_column(headers, ("客户", "姓名"))
    address_col = find_column(headers, ("住址",)) or find_column(headers, ("地址",))
    payment_col = find_column(headers, ("付款方式",)) or find_column(headers, ("支付", "方式"))
    sequence_col = find_column(headers, ("编号",)) or find_column(headers, ("序号",))
    if not name_col:
        raise ValueError("没有找到客户姓名/微信昵称列。需要表头包含“微信昵称”或“客户姓名”。")
    if not address_col:
        raise ValueError("没有找到客户地址列。需要表头包含“住址”或“地址”。")

    meal_pairs = build_meal_column_pairs(headers)
    if not meal_pairs:
        raise ValueError("没有找到订单主食列。需要表头包含“主食”和“周一/周二”等日期。")

    clients_by_key: dict[tuple[str, str], Client] = {}
    for csv_index, row in enumerate(rows, start=1):
        name = text_or_empty(row.get(name_col)) or f"未命名客户 #{csv_index}"
        address = text_or_empty(row.get(address_col))
        key = (name.strip(), normalized_address(address))
        client = clients_by_key.get(key)
        if client is None:
            client = Client(
                client_id=uuid.uuid4().hex,
                name=name,
                address=address,
                payment_method=text_or_empty(row.get(payment_col)) if payment_col else "",
            )
            clients_by_key[key] = client
        elif not client.payment_method and payment_col:
            client.payment_method = text_or_empty(row.get(payment_col))

        sequence = int(safe_float(row.get(sequence_col), csv_index)) if sequence_col else csv_index
        remarks = collect_remarks(row, headers)
        for staple_col, quantity_col, day in meal_pairs:
            staple = normalize_rice(row.get(staple_col))
            if not staple:
                continue
            quantity = parse_quantity(row.get(quantity_col)) if quantity_col else 1
            for _ in range(quantity):
                client.orders.append(
                    Order(
                        order_id=uuid.uuid4().hex,
                        staple=staple,
                        day=day,
                        submission_sequence=sequence,
                        remarks=remarks,
                    )
                )

    clients = list(clients_by_key.values())
    # A raw entry that contains no meals is not an active weekly customer.
    clients = [client for client in clients if client.orders]
    clients.sort(key=lambda c: (c.name.lower(), c.address.lower()))
    database = WeekDatabase(
        week_name=week_name,
        clients=clients,
        source_csv_name=csv_path.name,
    )
    database.recalculate_all()
    return database


class StorageManager:
    """Owns folder operations and all JSON/CSV reads and writes."""

    def __init__(self, base_dir: Path):
        self.base_dir = base_dir.expanduser().resolve()
        self.ensure_base_dir()

    def ensure_base_dir(self) -> None:
        self.base_dir.mkdir(parents=True, exist_ok=True)

    def week_dir(self, week_name: str) -> Path:
        return self.base_dir / unique_filename_component(week_name)

    def db_path(self, week_name: str) -> Path:
        return self.week_dir(week_name) / "week.json"

    def source_path(self, week_name: str) -> Path:
        return self.week_dir(week_name) / "source_raw.csv"

    def list_week_summaries(self) -> list[dict[str, str]]:
        """Return saved weeks so the launch page can reopen prior imports."""
        self.ensure_base_dir()
        summaries: list[dict[str, str]] = []
        for child in self.base_dir.iterdir():
            if child.is_dir() and (child / "week.json").exists():
                try:
                    with (child / "week.json").open("r", encoding="utf-8") as file:
                        data = json.load(file)
                    summaries.append(
                        {
                            "week_name": str(data.get("week_name") or child.name),
                            "source_csv_name": text_or_empty(data.get("source_csv_name")) or "source_raw.csv",
                            "updated_at": text_or_empty(data.get("updated_at")),
                        }
                    )
                except (OSError, json.JSONDecodeError):
                    # Invalid folders are intentionally skipped rather than deleting user data.
                    continue
        return sorted(summaries, key=lambda item: item["week_name"].lower())

    def list_weeks(self) -> list[str]:
        """Compatibility helper for code that needs names only."""
        return [summary["week_name"] for summary in self.list_week_summaries()]

    def save_week(self, database: WeekDatabase) -> None:
        target_dir = self.week_dir(database.week_name)
        target_dir.mkdir(parents=True, exist_ok=True)
        target = target_dir / "week.json"
        temporary = target.with_suffix(".json.tmp")
        with temporary.open("w", encoding="utf-8") as file:
            json.dump(database.to_dict(), file, ensure_ascii=False, indent=2)
        temporary.replace(target)

    def load_week(self, week_name: str) -> WeekDatabase:
        target = self.db_path(week_name)
        with target.open("r", encoding="utf-8") as file:
            return WeekDatabase.from_dict(json.load(file))

    def import_week(self, csv_path: Path, week_name: str) -> WeekDatabase:
        folder_name = unique_filename_component(week_name)
        if not folder_name:
            raise ValueError("周目名称只能包含中文、字母、数字、下划线或连字符。")
        if self.db_path(week_name).exists():
            raise FileExistsError(f"“{week_name}” 已存在。请换一个周目名称。")
        database = import_csv_to_week(csv_path, week_name)
        target_dir = self.week_dir(week_name)
        target_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(csv_path, self.source_path(week_name))
        self.save_week(database)
        return database

    def export_orders_csv(self, database: WeekDatabase) -> Path:
        target = self.week_dir(database.week_name) / "orders_export.csv"
        headers = [
            "周目", "日期", "提交顺序序号", "客户姓名", "客户地址", "身份", "付款方式",
            "主食/碳水", "备注", "折扣", "配送费", "订单价格", "本周需支付",
            "本周已支付", "转账记录", "本周未支付", "订单是否已支付",
        ]
        database.recalculate_all()
        with target.open("w", encoding="utf-8-sig", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=headers)
            writer.writeheader()
            for client, order in sorted(
                database.all_orders(),
                key=lambda item: (DAY_ORDER.get(item[1].day, 99), item[1].submission_sequence, item[0].name),
            ):
                writer.writerow(
                    {
                        "周目": database.week_name,
                        "日期": order.day,
                        "提交顺序序号": order.submission_sequence,
                        "客户姓名": client.name,
                        "客户地址": client.address,
                        "身份": client.identity,
                        "付款方式": client.payment_method,
                        "主食/碳水": order.staple,
                        "备注": order.remarks,
                        "折扣": f"{client.discount:.2f}",
                        "配送费": f"{order.delivery_fee:.2f}",
                        "订单价格": f"{order.price:.2f}",
                        "本周需支付": f"{client.amount_due:.2f}",
                        "本周已支付": f"{client.amount_paid:.2f}",
                        "转账记录": " | ".join(
                            f"{record.recorded_at.replace('T', ' ')} {record.amount:.2f}"
                            + (f"（{record.note}）" if record.note else "")
                            for record in client.payment_records
                        ),
                        "本周未支付": f"{client.balance:.2f}",
                        "订单是否已支付": "是" if order.is_paid else "否",
                    }
                )
        return target

    def delete_week(self, week_name: str) -> None:
        folder = self.week_dir(week_name)
        if folder.exists():
            shutil.rmtree(folder)


def load_base_dir() -> Path:
    try:
        if APP_CONFIG.exists():
            data = json.loads(APP_CONFIG.read_text(encoding="utf-8"))
            selected = data.get("data_dir")
            if selected:
                return Path(selected)
    except (OSError, json.JSONDecodeError):
        pass
    return DEFAULT_DATA_DIR


def persist_base_dir(base_dir: Path) -> None:
    APP_CONFIG.write_text(json.dumps({"data_dir": str(base_dir)}, ensure_ascii=False, indent=2), encoding="utf-8")


# ------------------------------
# Small dialogs
# ------------------------------
class ImportWeekDialog(QDialog):
    def __init__(self, parent: QWidget | None = None):
        super().__init__(parent)
        self.setWindowTitle("导入本周原始 CSV")
        self.setModal(True)
        self.resize(560, 150)

        layout = QVBoxLayout(self)
        form = QFormLayout()
        self.week_name_edit = QLineEdit()
        self.week_name_edit.setPlaceholderText("例如：week1、2026_06_22")
        self.csv_edit = QLineEdit()
        self.csv_edit.setReadOnly(True)
        browse = QPushButton("选择 CSV…")
        browse.clicked.connect(self.choose_csv)
        csv_row = QHBoxLayout()
        csv_row.addWidget(self.csv_edit, 1)
        csv_row.addWidget(browse)

        form.addRow("周目名称：", self.week_name_edit)
        form.addRow("原始 CSV：", csv_row)
        layout.addLayout(form)

        hint = QLabel("系统会生成独立的 week.json 数据库，并复制一份原始 CSV 作为备份。")
        hint.setWordWrap(True)
        hint.setStyleSheet("color: #666;")
        layout.addWidget(hint)
        buttons = QDialogButtonBox(QDialogButtonBox.StandardButton.Cancel | QDialogButtonBox.StandardButton.Ok)
        buttons.accepted.connect(self.validate_and_accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

    def choose_csv(self) -> None:
        path, _ = QFileDialog.getOpenFileName(self, "选择原始订单 CSV", "", "CSV 文件 (*.csv);;所有文件 (*)")
        if path:
            self.csv_edit.setText(path)

    @property
    def week_name(self) -> str:
        return self.week_name_edit.text().strip()

    @property
    def csv_path(self) -> Optional[Path]:
        text = self.csv_edit.text().strip()
        return Path(text) if text else None

    def validate_and_accept(self) -> None:
        if not unique_filename_component(self.week_name):
            QMessageBox.warning(self, "周目名称无效", "请输入有效周目名称。")
            return
        if self.csv_path is None or not self.csv_path.exists():
            QMessageBox.warning(self, "未选择文件", "请选择存在的 CSV 文件。")
            return
        self.accept()


# ------------------------------
# Main management interface
# ------------------------------
class WeekSelectionPage(QWidget):
    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        layout = QVBoxLayout(self)
        layout.setContentsMargins(42, 32, 42, 32)
        layout.setSpacing(14)

        title = QLabel("选择或创建周目")
        title.setObjectName("pageTitle")
        subtitle = QLabel("每个周目保存为一个独立的 JSON 数据库，并保留导入时的原始 CSV。")
        subtitle.setStyleSheet("color: #666;")
        layout.addWidget(title)
        layout.addWidget(subtitle)

        top = QHBoxLayout()
        self.import_button = QPushButton("导入新的原始 CSV")
        self.import_button.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_FileDialogNewFolder))
        self.import_button.clicked.connect(window.import_new_week)
        self.open_folder_button = QPushButton("打开数据目录")
        self.open_folder_button.clicked.connect(window.open_data_folder)
        self.change_folder_button = QPushButton("更改数据目录")
        self.change_folder_button.clicked.connect(window.change_data_folder)
        top.addWidget(self.import_button)
        top.addWidget(self.open_folder_button)
        top.addWidget(self.change_folder_button)
        top.addStretch(1)
        layout.addLayout(top)

        self.week_list = QListWidget()
        self.week_list.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.week_list.itemDoubleClicked.connect(lambda _item: window.open_selected_week())
        layout.addWidget(self.week_list, 1)

        bottom = QHBoxLayout()
        self.open_button = QPushButton("打开所选周目")
        self.open_button.setDefault(True)
        self.open_button.clicked.connect(window.open_selected_week)
        self.delete_button = QPushButton("删除所选周目")
        self.delete_button.clicked.connect(window.delete_selected_week)
        bottom.addStretch(1)
        bottom.addWidget(self.delete_button)
        bottom.addWidget(self.open_button)
        layout.addLayout(bottom)

    def refresh(self) -> None:
        self.week_list.clear()
        week_summaries = self.window.storage.list_week_summaries()
        for summary in week_summaries:
            updated_at = summary["updated_at"].replace("T", " ") if summary["updated_at"] else "未知"
            item = QListWidgetItem(
                f"{summary['week_name']}\n"
                f"原始 CSV：{summary['source_csv_name']}    上次保存：{updated_at}"
            )
            item.setData(Qt.ItemDataRole.UserRole, summary["week_name"])
            self.week_list.addItem(item)
        if week_summaries:
            self.week_list.setCurrentRow(0)


class OverviewPage(QWidget):
    """Weekly summary plus a persistent, append-only cost ledger."""

    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window

        root_layout = QVBoxLayout(self)
        root_layout.setContentsMargins(0, 0, 0, 0)

        # The whole overview scrolls on short windows. The cost ledger itself
        # additionally has its own scrollable history table, preventing widgets
        # from being compressed into one another when notes or history are long.
        self.page_scroll = QScrollArea()
        self.page_scroll.setWidgetResizable(True)
        self.page_scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.page_scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.page_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        root_layout.addWidget(self.page_scroll)

        content = QWidget()
        content.setMinimumWidth(860)
        layout = QVBoxLayout(content)
        layout.setContentsMargins(28, 24, 28, 28)
        layout.setSpacing(16)
        self.page_scroll.setWidget(content)

        self.week_title = QLabel()
        self.week_title.setObjectName("pageTitle")
        layout.addWidget(self.week_title)

        cards = QGridLayout()
        cards.setHorizontalSpacing(12)
        cards.setVerticalSpacing(12)
        self.card_labels: dict[str, QLabel] = {}
        definitions = [
            ("客户数", "clients"),
            ("总餐数", "orders"),
            ("本周净收入（应得）", "due"),
            ("本周净收入（已得）", "paid"),
            ("待收金额", "balance"),
            ("配送费合计", "delivery"),
            ("本周成本", "cost"),
            ("本周应得利润", "expected_profit"),
            ("本周已得利润", "received_profit"),
        ]
        for index, (caption, key) in enumerate(definitions):
            frame = QFrame()
            frame.setObjectName("metricCard")
            frame.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
            card_layout = QVBoxLayout(frame)
            card_layout.setContentsMargins(14, 12, 14, 12)
            caption_label = QLabel(caption)
            caption_label.setObjectName("metricCaption")
            caption_label.setWordWrap(True)
            value_label = QLabel("—")
            value_label.setObjectName("metricValue")
            value_label.setWordWrap(True)
            card_layout.addWidget(caption_label)
            card_layout.addWidget(value_label)
            self.card_labels[key] = value_label
            cards.addWidget(frame, index // 3, index % 3)
        layout.addLayout(cards)

        rule_group = QGroupBox("当前计费与利润规则")
        rule_layout = QVBoxLayout(rule_group)
        rule_text = QLabel(
            "每份餐基础价格为 $13.99；勾选“多大学生”身份的客户享 0.9 折。\n"
            "配送费不再根据距离自动计算：管理员在“管理员录入”中为每位客户填写一次每份订单配送费，系统会自动应用到该客户所有订单。\n"
            "本周应得利润 = 本周净收入（应得） − 本周成本；本周已得利润 = 本周净收入（已得） − 本周成本。\n"
            "成本记录按周保存，不会归属到某一位客户。"
        )
        rule_text.setWordWrap(True)
        rule_layout.addWidget(rule_text)
        layout.addWidget(rule_group)

        self.cost_group = QGroupBox("成本管理")
        self.cost_group.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        cost_layout = QVBoxLayout(self.cost_group)
        cost_layout.setContentsMargins(16, 18, 16, 16)
        cost_layout.setSpacing(12)

        cost_summary = QHBoxLayout()
        cost_summary.setSpacing(10)
        cost_summary.addWidget(QLabel("本周成本："))
        self.cost_total_label = QLabel("—")
        self.cost_total_label.setStyleSheet("font-size: 20px; font-weight: 700;")
        cost_summary.addWidget(self.cost_total_label)
        cost_summary.addStretch(1)
        cost_layout.addLayout(cost_summary)

        cost_hint = QLabel("每次只输入一笔新成本。系统会保存录入时间和备注，并自动计入本周成本、本周应得利润与本周已得利润。")
        cost_hint.setWordWrap(True)
        cost_hint.setStyleSheet("color: #666;")
        cost_layout.addWidget(cost_hint)

        add_cost_group = QGroupBox("添加本次成本")
        add_cost_form = QFormLayout(add_cost_group)
        add_cost_form.setContentsMargins(14, 16, 14, 14)
        add_cost_form.setHorizontalSpacing(16)
        add_cost_form.setVerticalSpacing(10)

        self.new_cost_spin = QDoubleSpinBox()
        self.new_cost_spin.setRange(0.0, 999999.99)
        self.new_cost_spin.setDecimals(2)
        self.new_cost_spin.setPrefix("$")
        self.new_cost_spin.setSingleStep(1.00)
        self.new_cost_spin.setMinimumHeight(32)

        self.cost_note_edit = QPlainTextEdit()
        self.cost_note_edit.setPlaceholderText("可选，例如：食材采购 / 包装材料 / 交通费")
        self.cost_note_edit.setFixedHeight(68)
        self.cost_note_edit.setWordWrapMode(QTextOption.WrapMode.WrapAtWordBoundaryOrAnywhere)
        self.cost_note_edit.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)

        self.add_cost_button = QPushButton("添加本次成本")
        self.add_cost_button.setMinimumHeight(34)
        self.add_cost_button.clicked.connect(self.add_cost)

        add_cost_form.addRow("本次新增成本：", self.new_cost_spin)
        add_cost_form.addRow("本次成本备注：", self.cost_note_edit)
        add_cost_form.addRow("", self.add_cost_button)
        cost_layout.addWidget(add_cost_group)

        history_heading = QLabel("历史成本添加记录")
        history_heading.setStyleSheet("font-weight: 700;")
        cost_layout.addWidget(history_heading)

        self.cost_table = QTableWidget(0, 4)
        self.cost_table.setHorizontalHeaderLabels(["记录时间", "金额", "备注", "操作"])
        self.cost_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.cost_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.cost_table.setAlternatingRowColors(True)
        self.cost_table.setWordWrap(True)
        self.cost_table.setMinimumHeight(260)
        self.cost_table.setMaximumHeight(330)
        self.cost_table.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.MinimumExpanding)
        self.cost_table.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.cost_table.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.cost_table.verticalHeader().setDefaultSectionSize(36)
        self.cost_table.verticalHeader().setMinimumSectionSize(34)
        self.cost_table.verticalHeader().setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        cost_header = self.cost_table.horizontalHeader()
        cost_header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        cost_header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        cost_header.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        cost_header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        cost_layout.addWidget(self.cost_table)

        layout.addWidget(self.cost_group)
        layout.addStretch(1)

    def refresh(self) -> None:
        db = self.window.current_db
        if db is None:
            return
        db.recalculate_all()
        all_orders = db.all_orders()
        delivery_total = sum(order.delivery_fee for _client, order in all_orders)
        self.week_title.setText(f"{db.week_name} · 本周概览")
        self.card_labels["clients"].setText(str(len(db.clients)))
        self.card_labels["orders"].setText(str(len(all_orders)))
        self.card_labels["due"].setText(money(db.total_due))
        self.card_labels["paid"].setText(money(db.total_paid))
        self.card_labels["balance"].setText(money(max(0.0, db.total_due - db.total_paid)))
        self.card_labels["delivery"].setText(money(delivery_total))
        self.card_labels["cost"].setText(money(db.total_cost))
        self.card_labels["expected_profit"].setText(money(db.expected_profit))
        self.card_labels["received_profit"].setText(money(db.received_profit))
        self.cost_total_label.setText(money(db.total_cost))
        self.refresh_cost_table(db)

    def refresh_cost_table(self, db: WeekDatabase) -> None:
        self.cost_table.setRowCount(0)
        # Every row remains reachable through the table's own scroll bar.
        for row_index, record in enumerate(db.cost_records):
            self.cost_table.insertRow(row_index)
            time_item = QTableWidgetItem(record.recorded_at.replace("T", " "))
            time_item.setData(Qt.ItemDataRole.UserRole, record.cost_id)
            amount_item = QTableWidgetItem(money(record.amount))
            note_item = QTableWidgetItem(record.note)
            note_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
            self.cost_table.setItem(row_index, 0, time_item)
            self.cost_table.setItem(row_index, 1, amount_item)
            self.cost_table.setItem(row_index, 2, note_item)
            delete_button = QPushButton("删除")
            delete_button.setMinimumHeight(28)
            delete_button.clicked.connect(lambda _checked=False, cost_id=record.cost_id: self.delete_cost(cost_id))
            self.cost_table.setCellWidget(row_index, 3, delete_button)
        self.cost_table.resizeRowsToContents()

    def add_cost(self, _checked: bool = False) -> None:
        db = self.window.current_db
        if db is None:
            return
        amount = round(self.new_cost_spin.value(), 2)
        if amount <= EPSILON:
            QMessageBox.warning(self, "无法添加成本", "请输入大于 $0.00 的成本金额。")
            return
        try:
            db.add_cost(amount, self.cost_note_edit.toPlainText())
            self.window.save_current_db()
        except (OSError, ValueError) as exc:
            QMessageBox.critical(self, "保存失败", f"无法保存成本记录：\n{exc}")
            return
        self.new_cost_spin.setValue(0.0)
        self.cost_note_edit.clear()
        self.window.refresh_data_views()

    def delete_cost(self, cost_id: str) -> None:
        db = self.window.current_db
        if db is None:
            return
        record = next((item for item in db.cost_records if item.cost_id == cost_id), None)
        if record is None:
            return
        answer = QMessageBox.question(
            self,
            "确认删除成本记录",
            f"确定要删除 {money(record.amount)} 的成本记录吗？\n此操作会立即更新本周成本、本周应得利润与本周已得利润。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if answer != QMessageBox.StandardButton.Yes:
            return
        db.remove_cost(cost_id)
        self.window.save_current_db()
        self.window.refresh_data_views()


class DateViewPage(QWidget):
    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        layout = QVBoxLayout(self)
        layout.setContentsMargins(20, 20, 20, 20)

        help_text = QLabel(
            "按日期分组。每个日期标题显示白米饭/杂粮饭数量；展开后可查看每一份餐及其配送信息。"
            "客户地址和备注均完整显示，必要时可使用底部横向滚动条。"
        )
        help_text.setWordWrap(True)
        help_text.setStyleSheet("color: #666;")
        layout.addWidget(help_text)

        self.tree = QTreeWidget()
        self.tree.setColumnCount(7)
        self.tree.setHeaderLabels(["日期 / 客户", "提交序号", "主食", "客户地址", "备注", "配送费", "价格"])
        self.tree.setAlternatingRowColors(True)
        self.tree.setUniformRowHeights(False)
        self.tree.setWordWrap(True)
        self.tree.setTextElideMode(Qt.TextElideMode.ElideNone)
        self.tree.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        header = self.tree.header()
        header.setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        layout.addWidget(self.tree, 1)

    def refresh(self) -> None:
        self.tree.clear()
        db = self.window.current_db
        if db is None:
            return
        db.recalculate_all()
        grouped: dict[str, list[tuple[Client, Order]]] = defaultdict(list)
        for client, order in db.all_orders():
            grouped[order.day].append((client, order))

        for day in sorted(grouped, key=lambda item: DAY_ORDER.get(item, 99)):
            order_rows = sorted(grouped[day], key=lambda pair: (pair[1].submission_sequence, pair[0].name))
            white = sum(1 for _, order in order_rows if order.staple == "白米饭")
            grain = sum(1 for _, order in order_rows if order.staple == "杂粮饭")
            parent = QTreeWidgetItem([f"{day}（白米饭 {white} 份｜杂粮饭 {grain} 份）"])
            parent.setFirstColumnSpanned(True)
            parent.setExpanded(True)
            parent.setData(0, Qt.ItemDataRole.UserRole, day)
            font = parent.font(0)
            font.setBold(True)
            parent.setFont(0, font)
            self.tree.addTopLevelItem(parent)
            for client, order in order_rows:
                child = QTreeWidgetItem([
                    client.name,
                    str(order.submission_sequence),
                    order.staple,
                    client.address,
                    order.remarks,
                    money(order.delivery_fee),
                    money(order.price),
                ])
                child.setData(0, Qt.ItemDataRole.UserRole, client.client_id)
                parent.addChild(child)


class CustomerViewPage(QWidget):
    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        layout = QVBoxLayout(self)
        layout.setContentsMargins(20, 20, 20, 20)

        help_text = QLabel("按客户分组。父行显示客户整周汇总；展开后显示每一份餐。")
        help_text.setStyleSheet("color: #666;")
        layout.addWidget(help_text)

        self.tree = QTreeWidget()
        self.tree.setColumnCount(9)
        self.tree.setHeaderLabels([
            "客户 / 订单日期", "地址 / 提交序号", "身份", "付款方式 / 主食", "订单数 / 备注",
            "本周需支付 / 配送费", "本周已支付 / 单价", "未支付 / 订单状态", "折扣",
        ])
        self.tree.setAlternatingRowColors(True)
        self.tree.setWordWrap(True)
        header = self.tree.header()
        header.setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
        layout.addWidget(self.tree, 1)

    def refresh(self) -> None:
        self.tree.clear()
        db = self.window.current_db
        if db is None:
            return
        db.recalculate_all()
        for client in sorted(db.clients, key=lambda c: c.name.lower()):
            parent = QTreeWidgetItem([
                client.name,
                client.address,
                client.identity,
                client.payment_method,
                str(len(client.orders)),
                money(client.amount_due),
                money(client.amount_paid),
                money(client.balance),
                f"{client.discount:.2f}",
            ])
            parent.setData(0, Qt.ItemDataRole.UserRole, client.client_id)
            parent.setExpanded(False)
            font = parent.font(0)
            font.setBold(True)
            parent.setFont(0, font)
            self.tree.addTopLevelItem(parent)
            for order in sorted(client.orders, key=lambda item: (DAY_ORDER.get(item.day, 99), item.submission_sequence)):
                child = QTreeWidgetItem([
                    order.day,
                    str(order.submission_sequence),
                    "",
                    order.staple,
                    order.remarks,
                    money(order.delivery_fee),
                    money(order.price),
                    "已支付" if order.is_paid else "未结清",
                    "",
                ])
                parent.addChild(child)


class ManualEntryPage(QWidget):
    """Admin panel for client metadata and an append-only weekly transfer ledger."""

    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        self.loading = False
        self.current_client_id: Optional[str] = None

        main_layout = QVBoxLayout(self)
        main_layout.setContentsMargins(20, 20, 20, 20)
        intro = QLabel(
            "选择客户后输入管理员信息。老客户与多大学生可以同时勾选；付款方式会自动保存。"
            "请在此为每位客户填写一次“每份订单配送费”，系统会自动同步到该客户的所有订单；转账需通过“添加本次转账”逐笔记录。"
        )
        intro.setWordWrap(True)
        intro.setStyleSheet("color: #666;")
        main_layout.addWidget(intro)

        splitter = QSplitter(Qt.Orientation.Horizontal)
        splitter.setChildrenCollapsible(False)
        self.client_list = QListWidget()
        self.client_list.setMinimumWidth(280)
        self.client_list.currentItemChanged.connect(self.load_selected_client)
        splitter.addWidget(self.client_list)

        # Keep the entire right-hand editor vertically scrollable.  Without this
        # wrapper Qt can compress the transfer form/table when the window is
        # short, causing controls to visually collide and hiding the final rows.
        self.detail_scroll = QScrollArea()
        detail_scroll = self.detail_scroll
        detail_scroll.setWidgetResizable(True)
        detail_scroll.setFrameShape(QFrame.Shape.NoFrame)
        detail_scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        detail_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        detail_scroll.setMinimumWidth(650)

        detail = QWidget()
        detail.setMinimumHeight(1040)
        detail.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        detail_layout = QVBoxLayout(detail)
        detail_layout.setContentsMargins(0, 0, 12, 0)
        detail_layout.setSpacing(14)
        detail_scroll.setWidget(detail)

        info_group = QGroupBox("客户信息")
        form = QFormLayout(info_group)
        self.name_label = QLabel("—")
        self.name_label.setWordWrap(True)
        self.address_label = QLabel("—")
        self.address_label.setWordWrap(True)
        self.identity_widget, self.old_customer_check, self.uoft_student_check = make_identity_selector(info_group)
        self.payment_edit = QLineEdit()
        self.payment_edit.setPlaceholderText("付款方式（从 CSV 导入，可在此修正）")
        self.delivery_fee_spin = QDoubleSpinBox()
        self.delivery_fee_spin.setRange(0.0, 999999.99)
        self.delivery_fee_spin.setDecimals(2)
        self.delivery_fee_spin.setPrefix("$")
        self.delivery_fee_spin.setSingleStep(0.50)
        self.delivery_fee_spin.setToolTip("只需为该客户填写一次。保存后会自动成为该客户所有订单的配送费。")
        delivery_fee_hint = QLabel("每份订单配送费：仅需输入一次，保存后自动应用到该客户所有订单。")
        delivery_fee_hint.setWordWrap(True)
        delivery_fee_hint.setStyleSheet("color: #666;")
        form.addRow("客户姓名：", self.name_label)
        form.addRow("客户地址：", self.address_label)
        form.addRow("身份（可多选）：", self.identity_widget)
        form.addRow("付款方式：", self.payment_edit)
        form.addRow("每份订单配送费：", self.delivery_fee_spin)
        form.addRow("", delivery_fee_hint)
        detail_layout.addWidget(info_group)

        self.payment_group = QGroupBox("转账记录")
        payment_group = self.payment_group
        payment_group.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        payment_group.setMinimumHeight(500)
        payment_layout = QVBoxLayout(payment_group)
        payment_layout.setContentsMargins(14, 16, 14, 14)
        payment_layout.setSpacing(12)
        total_row = QHBoxLayout()
        total_row.addWidget(QLabel("累计已支付："))
        self.total_paid_label = QLabel("—")
        self.total_paid_label.setStyleSheet("font-weight: 700;")
        total_row.addWidget(self.total_paid_label)
        total_row.addStretch(1)
        payment_layout.addLayout(total_row)

        add_group = QGroupBox("添加本次转账")
        add_form = QFormLayout(add_group)
        add_form.setContentsMargins(12, 14, 12, 12)
        add_form.setHorizontalSpacing(14)
        add_form.setVerticalSpacing(10)
        self.new_transfer_spin = QDoubleSpinBox()
        self.new_transfer_spin.setRange(0.0, 999999.99)
        self.new_transfer_spin.setDecimals(2)
        self.new_transfer_spin.setPrefix("$")
        self.new_transfer_spin.setSingleStep(1.00)
        self.new_transfer_spin.setMinimumHeight(30)
        self.transfer_note_edit = QLineEdit()
        self.transfer_note_edit.setPlaceholderText("可选，例如：e-transfer / 转账人备注")
        self.transfer_note_edit.setMinimumHeight(30)
        self.add_transfer_button = QPushButton("添加本次转账")
        self.add_transfer_button.setMinimumHeight(32)
        self.add_transfer_button.clicked.connect(self.add_transfer)
        add_form.addRow("本次新转账金额：", self.new_transfer_spin)
        add_form.addRow("本次转账备注：", self.transfer_note_edit)
        add_form.addRow("", self.add_transfer_button)
        payment_layout.addWidget(add_group)

        payment_hint = QLabel("每次只输入一笔新转账。系统会保存记录时间和备注，并自动汇总为本周已支付金额。")
        payment_hint.setWordWrap(True)
        payment_hint.setStyleSheet("color: #666;")
        payment_layout.addWidget(payment_hint)

        history_label = QLabel("历史转账记录")
        history_label.setStyleSheet("font-weight: 700;")
        payment_layout.addWidget(history_label)

        self.payment_table = QTableWidget(0, 4)
        self.payment_table.setHorizontalHeaderLabels(["记录时间", "金额", "备注", "操作"])
        self.payment_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.payment_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.payment_table.setAlternatingRowColors(True)
        self.payment_table.setMinimumHeight(260)
        self.payment_table.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.MinimumExpanding)
        self.payment_table.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.payment_table.verticalHeader().setDefaultSectionSize(34)
        self.payment_table.verticalHeader().setMinimumSectionSize(34)
        payment_header = self.payment_table.horizontalHeader()
        payment_header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        payment_header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        payment_header.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        payment_header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        payment_layout.addWidget(self.payment_table)
        detail_layout.addWidget(payment_group)

        calculated_group = QGroupBox("自动计算结果")
        calculated_form = QFormLayout(calculated_group)
        self.discount_label = QLabel("—")
        self.delivery_total_label = QLabel("—")
        self.due_label = QLabel("—")
        self.balance_label = QLabel("—")
        self.status_label = QLabel("—")
        calculated_form.addRow("折扣：", self.discount_label)
        calculated_form.addRow("本周配送费合计：", self.delivery_total_label)
        calculated_form.addRow("本周需支付：", self.due_label)
        calculated_form.addRow("待收金额：", self.balance_label)
        calculated_form.addRow("订单支付状态：", self.status_label)
        detail_layout.addWidget(calculated_group)

        actions = QHBoxLayout()
        self.save_button = QPushButton("保存并重新计算")
        self.save_button.clicked.connect(self.save_current_client)
        self.saved_label = QLabel("")
        self.saved_label.setStyleSheet("color: #067647;")
        actions.addWidget(self.save_button)
        actions.addStretch(1)
        actions.addWidget(self.saved_label)
        detail_layout.addLayout(actions)
        detail_layout.addStretch(1)

        splitter.addWidget(detail_scroll)
        splitter.setStretchFactor(1, 1)
        splitter.setSizes([300, 1000])
        main_layout.addWidget(splitter, 1)

        self.old_customer_check.toggled.connect(self.auto_save)
        self.uoft_student_check.toggled.connect(self.auto_save)
        self.payment_edit.editingFinished.connect(self.auto_save)
        self.delivery_fee_spin.editingFinished.connect(self.auto_save)

    def refresh(self, choose_client_id: Optional[str] = None) -> None:
        db = self.window.current_db
        if db is None:
            return
        desired = choose_client_id or self.current_client_id
        self.loading = True
        self.client_list.clear()
        selection_row = 0
        for index, client in enumerate(sorted(db.clients, key=lambda c: c.name.lower())):
            short_address = client.address.replace("\n", " ").strip()
            if len(short_address) > 42:
                short_address = short_address[:42] + "…"
            item = QListWidgetItem(f"{client.name}\n{short_address}")
            item.setData(Qt.ItemDataRole.UserRole, client.client_id)
            self.client_list.addItem(item)
            if client.client_id == desired:
                selection_row = index
        self.loading = False
        if self.client_list.count():
            self.client_list.setCurrentRow(selection_row)
        else:
            self.current_client_id = None
            self.clear_form()

    def clear_form(self) -> None:
        self.loading = True
        self.name_label.setText("—")
        self.address_label.setText("—")
        set_identity_checkboxes(self.old_customer_check, self.uoft_student_check, "普通身份")
        self.payment_edit.clear()
        self.delivery_fee_spin.setValue(0)
        self.new_transfer_spin.setValue(0)
        self.transfer_note_edit.clear()
        self.total_paid_label.setText("—")
        self.payment_table.setRowCount(0)
        for label in (self.discount_label, self.delivery_total_label, self.due_label, self.balance_label, self.status_label):
            label.setText("—")
        self.loading = False

    def selected_client(self) -> Optional[Client]:
        if self.current_client_id is None or self.window.current_db is None:
            return None
        return self.window.current_db.get_client(self.current_client_id)

    def load_selected_client(self, item: Optional[QListWidgetItem], _previous: Optional[QListWidgetItem] = None) -> None:
        if self.loading:
            return
        self.current_client_id = item.data(Qt.ItemDataRole.UserRole) if item else None
        client = self.selected_client()
        if client is None:
            self.clear_form()
            return
        self.loading = True
        self.name_label.setText(client.name)
        self.address_label.setText(client.address or "（CSV 未填写地址）")
        set_identity_checkboxes(self.old_customer_check, self.uoft_student_check, client.identity)
        self.payment_edit.setText(client.payment_method)
        self.delivery_fee_spin.setValue(client.delivery_fee)
        self.new_transfer_spin.setValue(0)
        self.transfer_note_edit.clear()
        self.loading = False
        self.refresh_payment_table(client)
        self.update_calculated_labels(client)
        self.saved_label.setText("")

    def read_form_into_client(self, client: Client) -> None:
        client.identity = identity_from_checkboxes(self.old_customer_check, self.uoft_student_check)
        client.payment_method = self.payment_edit.text().strip()
        client.delivery_fee = round(self.delivery_fee_spin.value(), 2)
        client.recalculate()

    def refresh_payment_table(self, client: Client) -> None:
        records = sorted(client.payment_records, key=lambda record: record.recorded_at, reverse=True)
        self.payment_table.setRowCount(len(records))
        for row, record in enumerate(records):
            self.payment_table.setItem(row, 0, QTableWidgetItem(record.recorded_at.replace("T", " ")))
            self.payment_table.setItem(row, 1, QTableWidgetItem(money(record.amount)))
            self.payment_table.setItem(row, 2, QTableWidgetItem(record.note))
            remove_button = QPushButton("删除")
            remove_button.clicked.connect(lambda _checked=False, payment_id=record.payment_id: self.delete_payment(payment_id))
            self.payment_table.setCellWidget(row, 3, remove_button)
        self.total_paid_label.setText(money(client.amount_paid))

    def add_transfer(self) -> None:
        client = self.selected_client()
        if client is None or self.window.current_db is None:
            QMessageBox.information(self, "尚未选择客户", "请先选择需要录入转账的客户。")
            return
        amount = round(self.new_transfer_spin.value(), 2)
        if amount <= EPSILON:
            QMessageBox.warning(self, "金额无效", "请输入大于 $0 的本次新转账金额。")
            return
        client.add_payment(amount, self.transfer_note_edit.text())
        self.new_transfer_spin.setValue(0)
        self.transfer_note_edit.clear()
        self.window.save_current_db()
        self.update_calculated_labels(client)
        self.refresh_payment_table(client)
        self.window.refresh_data_views(except_page=self)
        self.saved_label.setText("已添加并保存本次转账")

    def delete_payment(self, payment_id: str) -> None:
        client = self.selected_client()
        if client is None or self.window.current_db is None:
            return
        record = next((item for item in client.payment_records if item.payment_id == payment_id), None)
        if record is None:
            return
        answer = QMessageBox.question(
            self, "确认删除转账记录", f"确定要删除 {money(record.amount)} 的转账记录吗？\n此操作会立即改变客户的本周已支付金额。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No,
        )
        if answer != QMessageBox.StandardButton.Yes:
            return
        client.remove_payment(payment_id)
        self.window.save_current_db()
        self.update_calculated_labels(client)
        self.refresh_payment_table(client)
        self.window.refresh_data_views(except_page=self)
        self.saved_label.setText("已删除转账记录并保存")

    def update_calculated_labels(self, client: Client) -> None:
        client.recalculate()
        self.total_paid_label.setText(money(client.amount_paid))
        self.discount_label.setText(f"{client.discount:.2f}" + ("（多大学生）" if has_uoft_student(client.identity) else ""))
        self.delivery_total_label.setText(money(client.delivery_fee_total))
        self.due_label.setText(money(client.amount_due))
        self.balance_label.setText(money(client.balance))
        self.status_label.setText("已结清" if client.amount_paid + EPSILON >= client.amount_due else "未结清")

    def auto_save(self, _value: Any = None) -> None:
        if not self.loading:
            self.save_current_client(quiet=True)

    def save_current_client(self, _checked: bool = False, quiet: bool = False) -> None:
        client = self.selected_client()
        if client is None or self.window.current_db is None:
            return
        self.read_form_into_client(client)
        self.window.save_current_db()
        self.update_calculated_labels(client)
        self.window.refresh_data_views(except_page=self)
        self.saved_label.setText("已自动保存" if quiet else "已保存并重新计算")


class EditDataPage(QWidget):
    """Customer-grouped editor for all saved business fields in a weekly database."""

    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        self.loading = False
        self.current_client_id: Optional[str] = None

        main_layout = QVBoxLayout(self)
        main_layout.setContentsMargins(20, 20, 20, 20)
        main_layout.setSpacing(12)
        intro = QLabel(
            "统一管理当前周的客户、订单和转账记录。配送费在“管理员录入”中按客户输入一次，并自动同步到该客户所有订单；"
            "客户可同时拥有“老客户”和“多大学生”身份。"
        )
        intro.setWordWrap(True)
        intro.setStyleSheet("color: #666;")
        main_layout.addWidget(intro)

        self.workspace_tabs = QTabWidget()
        self.editor_tab = QWidget()
        editor_layout = QVBoxLayout(self.editor_tab)
        editor_layout.setContentsMargins(0, 0, 0, 0)

        splitter = QSplitter(Qt.Orientation.Horizontal)
        self.client_list = QListWidget()
        self.client_list.setMinimumWidth(300)
        self.client_list.setWordWrap(True)
        self.client_list.currentItemChanged.connect(self.load_selected_client)
        splitter.addWidget(self.client_list)

        detail = QWidget()
        detail_layout = QVBoxLayout(detail)
        detail_layout.setContentsMargins(0, 0, 0, 0)
        detail_layout.setSpacing(10)
        self.detail_tabs = QTabWidget()
        self.client_orders_tab = QWidget()
        self.payments_tab = QWidget()
        self.detail_tabs.addTab(self.client_orders_tab, "客户资料与订单")
        self.detail_tabs.addTab(self.payments_tab, "转账记录")
        detail_layout.addWidget(self.detail_tabs, 1)
        self._build_client_orders_tab()
        self._build_payments_tab()

        actions = QHBoxLayout()
        self.save_button = QPushButton("保存全部修改并重新计算")
        self.save_button.setDefault(True)
        self.save_button.clicked.connect(self.save_current_client)
        self.revert_button = QPushButton("放弃未保存修改")
        self.revert_button.clicked.connect(self.revert_current_client)
        self.delete_client_button = QPushButton("删除此客户")
        self.delete_client_button.clicked.connect(self.delete_current_client)
        self.status_label = QLabel("")
        self.status_label.setStyleSheet("color: #067647;")
        actions.addWidget(self.save_button)
        actions.addWidget(self.revert_button)
        actions.addWidget(self.delete_client_button)
        actions.addStretch(1)
        actions.addWidget(self.status_label)
        detail_layout.addLayout(actions)
        splitter.addWidget(detail)
        splitter.setStretchFactor(1, 1)
        editor_layout.addWidget(splitter, 1)

        self.add_orders_page = AddClientOrdersPage(window)
        self.workspace_tabs.addTab(self.editor_tab, "编辑已有客户")
        self.workspace_tabs.addTab(self.add_orders_page, "新增客户及订单")
        main_layout.addWidget(self.workspace_tabs, 1)

    def show_editor_workspace(self, client_id: Optional[str] = None) -> None:
        self.workspace_tabs.setCurrentWidget(self.editor_tab)
        self.refresh(choose_client_id=client_id)

    def show_new_client_workspace(self) -> None:
        self.add_orders_page.prepare_for_open()
        self.workspace_tabs.setCurrentWidget(self.add_orders_page)

    def show_existing_client_order_workspace(self, client_id: Optional[str] = None) -> None:
        self.show_editor_workspace(client_id)
        self.detail_tabs.setCurrentWidget(self.client_orders_tab)
        if self.selected_client() is not None:
            self.status_label.setText("可在订单表格上方点击“添加一份订单”为此客户补录订单。")

    def _build_client_orders_tab(self) -> None:
        layout = QVBoxLayout(self.client_orders_tab)
        layout.setContentsMargins(8, 10, 8, 8)
        layout.setSpacing(12)

        info_group = QGroupBox("客户资料")
        form = QFormLayout(info_group)
        # Reserve fixed vertical space for a multi-line delivery address.  Without
        # this, some Qt/font-scale combinations can let the text viewport paint
        # into the following form row, visually colliding with the identity
        # selector.  Four address lines remain visible; extra text stays safely
        # inside this editor and can be reached with its own scrollbar.
        form.setVerticalSpacing(10)
        form.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop)
        form.setFormAlignment(Qt.AlignmentFlag.AlignTop)
        self.name_edit = QLineEdit()
        self.name_edit.setPlaceholderText("客户姓名 / 微信昵称")
        self.address_edit = QPlainTextEdit()
        self.address_edit.setPlaceholderText("完整配送地址")
        self.address_edit.setFixedHeight(108)
        self.address_edit.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.address_edit.setLineWrapMode(QPlainTextEdit.LineWrapMode.WidgetWidth)
        self.address_edit.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.address_edit.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.identity_widget, self.old_customer_check, self.uoft_student_check = make_identity_selector(info_group)
        self.payment_method_edit = QLineEdit()
        self.payment_method_edit.setPlaceholderText("例如：e-transfer、现金")
        self.due_label = QLabel("—")
        self.paid_label = QLabel("—")
        self.balance_label = QLabel("—")
        self.delivery_fee_label = QLabel("—")
        self.delivery_total_label = QLabel("—")
        for label in (self.due_label, self.paid_label, self.balance_label, self.delivery_fee_label, self.delivery_total_label):
            label.setStyleSheet("font-weight: 700;")
        form.addRow("客户姓名：", self.name_edit)
        form.addRow("完整配送地址：", self.address_edit)
        form.addRow("身份（可多选）：", self.identity_widget)
        form.addRow("付款方式：", self.payment_method_edit)
        form.addRow("每份订单配送费（管理员录入）：", self.delivery_fee_label)
        form.addRow("本周配送费合计（自动）：", self.delivery_total_label)
        form.addRow("本周需支付（自动）：", self.due_label)
        form.addRow("本周已支付（自动）：", self.paid_label)
        form.addRow("待收金额（自动）：", self.balance_label)

        # Let the customer-information block keep its real form height.  The
        # outer page can be short when the order list is long or the app is at
        # its minimum window size; a local scroll area prevents QFormLayout from
        # compressing rows on top of one another.  This is especially important
        # for multi-line delivery addresses immediately before the identity row.
        info_group.setMinimumHeight(400)
        info_group.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.MinimumExpanding)
        self.client_info_scroll = QScrollArea()
        self.client_info_scroll.setWidgetResizable(True)
        self.client_info_scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.client_info_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.client_info_scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.client_info_scroll.setMinimumHeight(230)
        self.client_info_scroll.setMaximumHeight(400)
        self.client_info_scroll.setWidget(info_group)
        layout.addWidget(self.client_info_scroll, 1)

        orders_group = QGroupBox("该客户的订单")
        orders_layout = QVBoxLayout(orders_group)
        orders_hint = QLabel(
            "每一行代表一份独立餐。可修改日期、主食、提交序号和备注；配送费在“管理员录入”中按客户设置一次，并自动同步。"
            "新增订单会默认带入该客户最近一条非空备注，仍可自行修改。"
        )
        orders_hint.setWordWrap(True)
        orders_hint.setStyleSheet("color: #666;")
        self.add_order_button = QPushButton("添加一份订单")
        self.add_order_button.setMinimumWidth(132)
        self.add_order_button.clicked.connect(self.add_order_row)
        orders_header = QHBoxLayout()
        orders_header.addWidget(orders_hint, 1)
        orders_header.addWidget(self.add_order_button, 0, Qt.AlignmentFlag.AlignTop)
        orders_layout.addLayout(orders_header)

        self.orders_table = QTableWidget(0, 7)
        self.orders_table.setHorizontalHeaderLabels(["日期", "主食/碳水", "提交序号", "备注", "配送费（管理员录入）", "价格（自动）", "操作"])
        self.orders_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.orders_table.setAlternatingRowColors(True)
        # Keep this low enough that the table itself is never clipped by the
        # surrounding form at the app's minimum window size. It can still grow
        # naturally on larger displays, and its own scrollbar handles long lists.
        self.orders_table.setMinimumHeight(96)
        # Use pixel scrolling instead of item-by-item scrolling. Together with the
        # invisible bottom guard row added below, this guarantees that the final
        # real order can be moved completely above the table's lower border on
        # every display scale / font size.
        self.orders_table.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.orders_table.setSortingEnabled(False)
        header = self.orders_table.horizontalHeader()
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(6, QHeaderView.ResizeMode.ResizeToContents)
        orders_layout.addWidget(self.orders_table, 1)
        layout.addWidget(orders_group, 1)

        self.old_customer_check.toggled.connect(lambda _checked: self.refresh_order_price_previews())
        self.uoft_student_check.toggled.connect(lambda _checked: self.refresh_order_price_previews())

    def _build_payments_tab(self) -> None:
        layout = QVBoxLayout(self.payments_tab)
        layout.setContentsMargins(8, 10, 8, 8)
        layout.setSpacing(12)
        tip = QLabel("可编辑历史转账的录入时间、金额和备注，或添加/删除转账记录。金额必须大于 $0；保存后会重新汇总。")
        tip.setWordWrap(True)
        tip.setStyleSheet("color: #666;")
        layout.addWidget(tip)
        self.payment_table = QTableWidget(0, 4)
        self.payment_table.setHorizontalHeaderLabels(["记录时间", "金额", "备注", "操作"])
        self.payment_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.payment_table.setAlternatingRowColors(True)
        self.payment_table.setMinimumHeight(360)
        self.payment_table.setSortingEnabled(False)
        header = self.payment_table.horizontalHeader()
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        layout.addWidget(self.payment_table, 1)
        actions = QHBoxLayout()
        self.add_payment_button = QPushButton("添加一笔转账记录")
        self.add_payment_button.clicked.connect(self.add_payment_row)
        actions.addWidget(self.add_payment_button)
        actions.addStretch(1)
        layout.addLayout(actions)

    def refresh(self, choose_client_id: Optional[str] = None) -> None:
        db = self.window.current_db
        if db is None:
            return
        desired = choose_client_id or self.current_client_id
        self.loading = True
        self.client_list.clear()
        selected_row = 0
        for index, client in enumerate(sorted(db.clients, key=lambda item: (item.name.lower(), item.address.lower()))):
            full_address = client.address.replace("\n", " ").strip() or "（未填写地址）"
            item = QListWidgetItem(f"{client.name}\n{full_address}")
            item.setData(Qt.ItemDataRole.UserRole, client.client_id)
            self.client_list.addItem(item)
            if client.client_id == desired:
                selected_row = index
        self.loading = False
        if self.client_list.count():
            self.client_list.setCurrentRow(selected_row)
        else:
            self.current_client_id = None
            self.clear_form()

    def clear_form(self) -> None:
        self.loading = True
        self.name_edit.clear()
        self.address_edit.clear()
        set_identity_checkboxes(self.old_customer_check, self.uoft_student_check, "普通身份")
        self.payment_method_edit.clear()
        self.orders_table.setRowCount(0)
        self.payment_table.setRowCount(0)
        for label in (self.due_label, self.paid_label, self.balance_label, self.delivery_fee_label, self.delivery_total_label):
            label.setText("—")
        for button in (self.save_button, self.revert_button, self.delete_client_button, self.add_order_button, self.add_payment_button):
            button.setEnabled(False)
        self.status_label.setText("")
        self.loading = False

    def selected_client(self) -> Optional[Client]:
        if self.current_client_id is None or self.window.current_db is None:
            return None
        return self.window.current_db.get_client(self.current_client_id)

    def load_selected_client(self, item: Optional[QListWidgetItem], _previous: Optional[QListWidgetItem] = None) -> None:
        if self.loading:
            return
        self.current_client_id = item.data(Qt.ItemDataRole.UserRole) if item else None
        client = self.selected_client()
        if client is None:
            self.clear_form()
            return
        self.loading = True
        client.recalculate()
        self.name_edit.setText(client.name)
        self.address_edit.setPlainText(client.address)
        set_identity_checkboxes(self.old_customer_check, self.uoft_student_check, client.identity)
        self.payment_method_edit.setText(client.payment_method)
        self.load_order_rows(client)
        self.load_payment_rows(client)
        self.update_calculated_labels(client)
        for button in (self.save_button, self.revert_button, self.delete_client_button, self.add_order_button, self.add_payment_button):
            button.setEnabled(True)
        self.status_label.setText("")
        self.loading = False

    def _current_discount(self) -> float:
        return discount_for(identity_from_checkboxes(self.old_customer_check, self.uoft_student_check))

    def _is_order_bottom_guard_row(self, row: int) -> bool:
        """Return True for the non-data row reserved as bottom scroll padding."""
        item = self.orders_table.item(row, 0)
        return bool(item is not None and item.data(Qt.ItemDataRole.UserRole) == "__bottom_scroll_guard__")

    def _remove_order_bottom_guard_row(self) -> None:
        """Remove the temporary bottom padding before appending a real order row."""
        last_row = self.orders_table.rowCount() - 1
        if last_row >= 0 and self._is_order_bottom_guard_row(last_row):
            self.orders_table.removeRow(last_row)

    def _add_order_bottom_guard_row(self) -> None:
        """Add harmless trailing space so the last actual order never clips.

        On some OS/display-scale combinations QTableWidget's scroll range ends
        exactly at the lower border of the final row. A small disabled, spanned
        row gives the scrollbar extra travel without becoming an order or being
        read during saving.
        """
        self._remove_order_bottom_guard_row()
        if self.orders_table.rowCount() <= 0:
            return
        row = self.orders_table.rowCount()
        self.orders_table.insertRow(row)
        self.orders_table.setRowHeight(row, 18)
        guard = QTableWidgetItem("")
        guard.setData(Qt.ItemDataRole.UserRole, "__bottom_scroll_guard__")
        guard.setFlags(Qt.ItemFlag.NoItemFlags)
        self.orders_table.setItem(row, 0, guard)
        # Suppress the automatically generated row number so the padding reads
        # as empty breathing room rather than a blank order row.
        self.orders_table.setVerticalHeaderItem(row, QTableWidgetItem(""))
        self.orders_table.setSpan(row, 0, 1, self.orders_table.columnCount())

    def _real_order_row_count(self) -> int:
        total = self.orders_table.rowCount()
        return total - 1 if total > 0 and self._is_order_bottom_guard_row(total - 1) else total

    def _create_order_row(self, order: Optional[Order] = None) -> None:
        # Always insert real rows before the trailing bottom guard row.
        self._remove_order_bottom_guard_row()
        row = self.orders_table.rowCount()
        self.orders_table.insertRow(row)
        order = order or Order(order_id=uuid.uuid4().hex, staple="白米饭", day="周一", submission_sequence=self.next_submission_sequence())
        day_combo = QComboBox(); day_combo.addItems(DAY_NAMES); day_combo.setCurrentText(order.day if order.day in DAY_NAMES else "周一")
        day_combo.setProperty("order_id", order.order_id)
        staple_combo = QComboBox(); staple_combo.addItems(["白米饭", "杂粮饭"]); staple_combo.setCurrentText(order.staple if order.staple in {"白米饭", "杂粮饭"} else "白米饭")
        sequence_spin = QSpinBox(); sequence_spin.setRange(0, 999999999); sequence_spin.setValue(max(0, int(order.submission_sequence)))
        remarks_edit = QLineEdit(order.remarks); remarks_edit.setPlaceholderText("可选，例如：不要香菜、门禁说明")
        fee_item = QTableWidgetItem(money(max(0.0, self._current_delivery_fee())))
        fee_item.setFlags(fee_item.flags() & ~Qt.ItemFlag.ItemIsEditable)
        fee_item.setToolTip("在“管理员录入”中为该客户设置一次配送费后，所有订单会自动同步。")
        price_item = QTableWidgetItem("—"); price_item.setFlags(price_item.flags() & ~Qt.ItemFlag.ItemIsEditable)
        delete_button = QPushButton("删除")
        delete_button.setToolTip("此操作尚未写入数据库；点击底部保存按钮后才会正式删除。")
        delete_button.clicked.connect(lambda _checked=False, button=delete_button: self.remove_order_row_for_button(button))
        self.orders_table.setCellWidget(row, 0, day_combo)
        self.orders_table.setCellWidget(row, 1, staple_combo)
        self.orders_table.setCellWidget(row, 2, sequence_spin)
        self.orders_table.setCellWidget(row, 3, remarks_edit)
        self.orders_table.setItem(row, 4, fee_item)
        self.orders_table.setItem(row, 5, price_item)
        self.orders_table.setCellWidget(row, 6, delete_button)
        self.refresh_order_price_previews()

    def _current_delivery_fee(self) -> float:
        client = self.selected_client()
        return round(max(0.0, client.delivery_fee), 2) if client is not None else 0.0

    def refresh_order_price_previews(self) -> None:
        discount = self._current_discount()
        fee = self._current_delivery_fee()
        for row in range(self._real_order_row_count()):
            fee_item = self.orders_table.item(row, 4)
            price_item = self.orders_table.item(row, 5)
            if fee_item is not None:
                fee_item.setText(money(fee))
            if price_item is not None:
                price_item.setText(money(UNIT_PRICE * discount + fee))

    def load_order_rows(self, client: Client) -> None:
        self.orders_table.setRowCount(0)
        for order in sorted(client.orders, key=lambda item: (DAY_ORDER.get(item.day, 99), item.submission_sequence, item.order_id)):
            self._create_order_row(order)
        self._add_order_bottom_guard_row()
        self.refresh_order_price_previews()

    def next_submission_sequence(self) -> int:
        db = self.window.current_db
        return max((order.submission_sequence for _client, order in db.all_orders()), default=0) + 1 if db else 1

    def default_remarks_for_current_client(self) -> str:
        client = self.selected_client()
        if client is None:
            return ""
        for order in reversed(client.orders):
            if order.remarks.strip():
                return order.remarks.strip()
        return ""

    def add_order_row(self) -> None:
        client = self.selected_client()
        if client is None:
            return
        self._create_order_row(Order(order_id=uuid.uuid4().hex, staple="白米饭", day="周一", submission_sequence=self.next_submission_sequence(), remarks=self.default_remarks_for_current_client(), delivery_fee=client.delivery_fee))
        self._add_order_bottom_guard_row()
        self.status_label.setText("已添加一行新订单；备注已预填，配送费会沿用该客户在“管理员录入”中设置的金额。")

    def remove_order_row_for_button(self, button: QPushButton) -> None:
        for row in range(self._real_order_row_count()):
            if self.orders_table.cellWidget(row, 6) is button:
                self.orders_table.removeRow(row)
                self._add_order_bottom_guard_row()
                self.status_label.setText("订单删除已暂存；请点击“保存全部修改并重新计算”。")
                self.refresh_order_price_previews()
                return

    def _create_payment_row(self, record: Optional[PaymentRecord] = None) -> None:
        row = self.payment_table.rowCount(); self.payment_table.insertRow(row)
        record = record or PaymentRecord(payment_id=uuid.uuid4().hex, amount=0.0, recorded_at=now_iso())
        time_edit = QLineEdit(record.recorded_at.replace("T", " ")); time_edit.setProperty("payment_id", record.payment_id); time_edit.setPlaceholderText("例如：2026-06-22 19:30:00")
        amount_spin = QDoubleSpinBox(); amount_spin.setRange(0.0, 999999.99); amount_spin.setDecimals(2); amount_spin.setPrefix("$"); amount_spin.setSingleStep(1.00); amount_spin.setValue(record.amount)
        note_edit = QLineEdit(record.note); note_edit.setPlaceholderText("可选，例如：e-transfer / 转账人备注")
        delete_button = QPushButton("删除")
        delete_button.clicked.connect(lambda _checked=False, button=delete_button: self.remove_payment_row_for_button(button))
        self.payment_table.setCellWidget(row, 0, time_edit); self.payment_table.setCellWidget(row, 1, amount_spin); self.payment_table.setCellWidget(row, 2, note_edit); self.payment_table.setCellWidget(row, 3, delete_button)

    def load_payment_rows(self, client: Client) -> None:
        self.payment_table.setRowCount(0)
        for record in sorted(client.payment_records, key=lambda item: item.recorded_at, reverse=True):
            self._create_payment_row(record)

    def add_payment_row(self) -> None:
        if self.selected_client() is not None:
            self._create_payment_row()
            self.status_label.setText("已添加一行新转账记录；请填写金额后点击保存。")
            self.detail_tabs.setCurrentWidget(self.payments_tab)

    def remove_payment_row_for_button(self, button: QPushButton) -> None:
        for row in range(self.payment_table.rowCount()):
            if self.payment_table.cellWidget(row, 3) is button:
                self.payment_table.removeRow(row)
                self.status_label.setText("转账记录删除已暂存；请点击“保存全部修改并重新计算”。")
                return

    def update_calculated_labels(self, client: Client) -> None:
        client.recalculate()
        self.delivery_fee_label.setText(money(client.delivery_fee))
        self.delivery_total_label.setText(money(client.delivery_fee_total))
        self.due_label.setText(money(client.amount_due))
        self.paid_label.setText(money(client.amount_paid))
        self.balance_label.setText(money(client.balance))

    def _read_orders_from_table(self) -> tuple[Optional[list[Order]], Optional[str]]:
        orders: list[Order] = []
        # The final guard row is visual scroll padding only, never an order.
        for row in range(self._real_order_row_count()):
            day_combo = self.orders_table.cellWidget(row, 0); staple_combo = self.orders_table.cellWidget(row, 1)
            sequence_spin = self.orders_table.cellWidget(row, 2); remarks_edit = self.orders_table.cellWidget(row, 3)
            if not isinstance(day_combo, QComboBox) or not isinstance(staple_combo, QComboBox) or not isinstance(sequence_spin, QSpinBox):
                return None, f"第 {row + 1} 行订单控件异常，请重新打开此客户后再编辑。"
            if day_combo.currentText() not in DAY_NAMES or staple_combo.currentText() not in {"白米饭", "杂粮饭"}:
                return None, f"第 {row + 1} 行订单的日期或主食无效。"
            orders.append(Order(order_id=str(day_combo.property("order_id") or uuid.uuid4().hex), day=day_combo.currentText(), staple=staple_combo.currentText(), submission_sequence=sequence_spin.value(), remarks=remarks_edit.text().strip() if isinstance(remarks_edit, QLineEdit) else "", delivery_fee=self._current_delivery_fee()))
        return orders, None

    def _read_payments_from_table(self) -> tuple[Optional[list[PaymentRecord]], Optional[str]]:
        records: list[PaymentRecord] = []
        for row in range(self.payment_table.rowCount()):
            time_edit = self.payment_table.cellWidget(row, 0); amount_spin = self.payment_table.cellWidget(row, 1); note_edit = self.payment_table.cellWidget(row, 2)
            if not isinstance(time_edit, QLineEdit) or not isinstance(amount_spin, QDoubleSpinBox):
                return None, f"第 {row + 1} 行转账记录控件异常，请重新打开此客户后再编辑。"
            recorded_at = time_edit.text().strip(); amount = round(amount_spin.value(), 2)
            if not recorded_at:
                return None, f"第 {row + 1} 行转账记录缺少记录时间。"
            if amount <= EPSILON:
                return None, f"第 {row + 1} 行转账金额必须大于 $0；不需要的空白行请删除。"
            records.append(PaymentRecord(payment_id=str(time_edit.property("payment_id") or uuid.uuid4().hex), amount=amount, recorded_at=recorded_at.replace(" ", "T", 1), note=note_edit.text().strip() if isinstance(note_edit, QLineEdit) else ""))
        return records, None

    def save_current_client(self, _checked: bool = False) -> None:
        client = self.selected_client()
        if client is None or self.window.current_db is None:
            return
        name = self.name_edit.text().strip()
        if not name:
            QMessageBox.warning(self, "无法保存", "客户姓名不能为空。")
            return
        orders, order_error = self._read_orders_from_table()
        if order_error:
            QMessageBox.warning(self, "无法保存", order_error); return
        payments, payment_error = self._read_payments_from_table()
        if payment_error:
            QMessageBox.warning(self, "无法保存", payment_error); return
        assert orders is not None and payments is not None
        client.name = name
        client.address = self.address_edit.toPlainText().strip()
        client.identity = identity_from_checkboxes(self.old_customer_check, self.uoft_student_check)
        client.payment_method = self.payment_method_edit.text().strip()
        # Keep any legacy visible values synchronized with the one client-level fee.
        client.orders = orders
        client.payment_records = payments
        client.recalculate()
        self.window.save_current_db()
        self.refresh(choose_client_id=client.client_id)
        self.window.refresh_data_views(except_page=self, select_manual_client_id=client.client_id)
        self.status_label.setText("已保存全部修改，并已重新计算金额与订单状态。")

    def revert_current_client(self) -> None:
        if self.selected_client() is not None:
            self.load_selected_client(self.client_list.currentItem())
            self.status_label.setText("已放弃未保存修改，重新载入数据库中的内容。")

    def delete_current_client(self) -> None:
        client = self.selected_client(); db = self.window.current_db
        if client is None or db is None:
            return
        answer = QMessageBox.question(self, "确认删除客户", f"确定要删除客户“{client.name}”吗？\n这会删除该客户的 {len(client.orders)} 份订单和 {len(client.payment_records)} 条转账记录，且无法撤销。", QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No)
        if answer != QMessageBox.StandardButton.Yes:
            return
        db.clients = [item for item in db.clients if item.client_id != client.client_id]
        self.current_client_id = None
        self.window.save_current_db()
        self.window.refresh_data_views(select_manual_client_id=None)
        self.status_label.setText("客户及其订单、转账记录已删除并保存。")


class AddClientOrdersPage(QWidget):
    """Create a brand-new weekly client together with one or more manual orders."""

    def __init__(self, window: "OrderManagerWindow"):
        super().__init__()
        self.window = window
        main_layout = QVBoxLayout(self)
        main_layout.setContentsMargins(20, 20, 20, 20)
        main_layout.setSpacing(12)
        intro = QLabel("在此创建本周此前不存在的新客户并录入其第一批订单。保存后请到“管理员录入”为该客户填写一次每份订单配送费；系统会自动应用到全部订单。若客户已存在，请在“编辑已有客户”中补录订单。")
        intro.setWordWrap(True); intro.setStyleSheet("color: #666;")
        main_layout.addWidget(intro)
        self._build_new_client_form(main_layout)
        self.reset_form()

    def _build_new_client_form(self, main_layout: QVBoxLayout) -> None:
        client_group = QGroupBox("新客户信息")
        form = QFormLayout(client_group)
        self.new_name_edit = QLineEdit(); self.new_name_edit.setPlaceholderText("客户姓名 / 微信昵称")
        self.new_address_edit = QPlainTextEdit(); self.new_address_edit.setPlaceholderText("完整配送地址"); self.new_address_edit.setMinimumHeight(72)
        self.new_identity_widget, self.new_old_customer_check, self.new_uoft_student_check = make_identity_selector(client_group)
        self.new_payment_method_edit = QLineEdit(); self.new_payment_method_edit.setPlaceholderText("可选，例如：e-transfer、现金")
        self.new_sequence_spin = QSpinBox(); self.new_sequence_spin.setRange(0, 999999999)
        form.addRow("客户姓名：", self.new_name_edit)
        form.addRow("完整配送地址：", self.new_address_edit)
        form.addRow("身份（可多选）：", self.new_identity_widget)
        form.addRow("付款方式：", self.new_payment_method_edit)
        form.addRow("提交顺序编号：", self.new_sequence_spin)
        main_layout.addWidget(client_group)

        orders_group = QGroupBox("该客户的首批订单")
        orders_layout = QVBoxLayout(orders_group)
        hint = QLabel("每一行可填写一种订单；“份数”会生成相同数量的独立订单。配送费将在保存后由管理员在“管理员录入”中按客户填写一次。")
        hint.setWordWrap(True); hint.setStyleSheet("color: #666;")
        orders_layout.addWidget(hint)
        self.new_orders_table = QTableWidget(0, 5)
        self.new_orders_table.setHorizontalHeaderLabels(["日期", "主食/碳水", "份数", "备注", "操作"])
        self.new_orders_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.new_orders_table.setAlternatingRowColors(True)
        self.new_orders_table.setMinimumHeight(230)
        header = self.new_orders_table.horizontalHeader()
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        orders_layout.addWidget(self.new_orders_table)
        controls = QHBoxLayout()
        self.add_new_order_button = QPushButton("添加订单行")
        self.add_new_order_button.clicked.connect(self.add_new_order_row)
        controls.addWidget(self.add_new_order_button); controls.addStretch(1)
        orders_layout.addLayout(controls)
        main_layout.addWidget(orders_group, 1)

        bottom = QHBoxLayout()
        self.new_status_label = QLabel(""); self.new_status_label.setStyleSheet("color: #067647;")
        self.reset_new_client_button = QPushButton("清空本页")
        self.reset_new_client_button.clicked.connect(self.reset_form)
        self.save_new_client_button = QPushButton("保存新客户及订单")
        self.save_new_client_button.setDefault(True)
        self.save_new_client_button.clicked.connect(self.save_new_client_and_orders)
        bottom.addWidget(self.reset_new_client_button); bottom.addWidget(self.save_new_client_button); bottom.addStretch(1); bottom.addWidget(self.new_status_label)
        main_layout.addLayout(bottom)

    def next_submission_sequence(self) -> int:
        db = self.window.current_db
        return max((order.submission_sequence for _client, order in db.all_orders()), default=0) + 1 if db else 1

    def add_new_order_row(self) -> None:
        row = self.new_orders_table.rowCount(); self.new_orders_table.insertRow(row)
        day_combo = QComboBox(); day_combo.addItems(DAY_NAMES); day_combo.setCurrentText("周一")
        staple_combo = QComboBox(); staple_combo.addItems(["白米饭", "杂粮饭"])
        quantity_spin = QSpinBox(); quantity_spin.setRange(1, 1000); quantity_spin.setValue(1)
        remarks_edit = QLineEdit(); remarks_edit.setPlaceholderText("可选，例如：不要香菜、门禁说明")
        delete_button = QPushButton("删除")
        delete_button.clicked.connect(lambda _checked=False, button=delete_button: self.remove_new_order_row(button))
        self.new_orders_table.setCellWidget(row, 0, day_combo); self.new_orders_table.setCellWidget(row, 1, staple_combo); self.new_orders_table.setCellWidget(row, 2, quantity_spin); self.new_orders_table.setCellWidget(row, 3, remarks_edit); self.new_orders_table.setCellWidget(row, 4, delete_button)

    def remove_new_order_row(self, button: QPushButton) -> None:
        for row in range(self.new_orders_table.rowCount()):
            if self.new_orders_table.cellWidget(row, 4) is button:
                self.new_orders_table.removeRow(row); return

    def clear_new_order_rows(self) -> None:
        self.new_orders_table.setRowCount(0)

    def collect_order_specs(self) -> tuple[Optional[list[dict[str, Any]]], Optional[str]]:
        if self.new_orders_table.rowCount() <= 0:
            return None, "请至少添加一行订单。"
        specs: list[dict[str, Any]] = []
        for row in range(self.new_orders_table.rowCount()):
            day_combo = self.new_orders_table.cellWidget(row, 0); staple_combo = self.new_orders_table.cellWidget(row, 1); quantity_spin = self.new_orders_table.cellWidget(row, 2); remarks_edit = self.new_orders_table.cellWidget(row, 3)
            if not isinstance(day_combo, QComboBox) or not isinstance(staple_combo, QComboBox) or not isinstance(quantity_spin, QSpinBox):
                return None, f"第 {row + 1} 行订单信息不完整。"
            if day_combo.currentText() not in DAY_NAMES or staple_combo.currentText() not in {"白米饭", "杂粮饭"} or quantity_spin.value() < 1:
                return None, f"第 {row + 1} 行订单信息无效。"
            specs.append({"day": day_combo.currentText(), "staple": staple_combo.currentText(), "quantity": quantity_spin.value(), "remarks": remarks_edit.text().strip() if isinstance(remarks_edit, QLineEdit) else ""})
        return specs, None

    @staticmethod
    def append_order_specs(client: Client, order_specs: list[dict[str, Any]], submission_sequence: int) -> int:
        added = 0
        for spec in order_specs:
            for _ in range(spec["quantity"]):
                client.orders.append(Order(order_id=uuid.uuid4().hex, staple=spec["staple"], day=spec["day"], submission_sequence=submission_sequence, remarks=spec["remarks"], delivery_fee=client.delivery_fee))
                added += 1
        return added

    def reset_form(self) -> None:
        self.new_name_edit.clear(); self.new_address_edit.clear(); set_identity_checkboxes(self.new_old_customer_check, self.new_uoft_student_check, "普通身份")
        self.new_payment_method_edit.clear(); self.new_sequence_spin.setValue(self.next_submission_sequence()); self.clear_new_order_rows(); self.add_new_order_row(); self.new_status_label.setText(""); self.new_name_edit.setFocus()

    def prepare_for_open(self) -> None:
        self.reset_form()

    def validate_new_client_form(self) -> tuple[Optional[dict[str, Any]], Optional[str]]:
        if self.window.current_db is None:
            return None, "请先打开一个周目。"
        name = self.new_name_edit.text().strip(); address = self.new_address_edit.toPlainText().strip()
        if not name: return None, "请填写客户姓名。"
        if not address: return None, "请填写完整配送地址。"
        order_specs, error = self.collect_order_specs()
        if error: return None, error
        assert order_specs is not None
        return {"name": name, "address": address, "identity": identity_from_checkboxes(self.new_old_customer_check, self.new_uoft_student_check), "payment_method": self.new_payment_method_edit.text().strip(), "submission_sequence": self.new_sequence_spin.value(), "orders": order_specs}, None

    def save_new_client_and_orders(self) -> None:
        data, error = self.validate_new_client_form()
        if error:
            QMessageBox.warning(self, "无法保存", error); return
        assert data is not None and self.window.current_db is not None
        duplicate = next((client for client in self.window.current_db.clients if client.name.strip() == data["name"] and normalized_address(client.address) == normalized_address(data["address"])), None)
        if duplicate is not None:
            QMessageBox.warning(self, "客户已存在", f"“{data['name']}”和相同地址已在本周客户列表中。\n系统将打开该客户的编辑页面；请在那里使用“添加一份订单”补录新订单。")
            self.window.show_order_management_page(duplicate.client_id); return
        client = Client(client_id=uuid.uuid4().hex, name=data["name"], address=data["address"], identity=data["identity"], payment_method=data["payment_method"])
        order_count = self.append_order_specs(client, data["orders"], data["submission_sequence"])
        client.recalculate()
        self.window.current_db.clients.append(client)
        self.window.current_db.clients.sort(key=lambda item: (item.name.lower(), item.address.lower()))
        self.window.save_current_db()
        self.window.refresh_data_views(select_manual_client_id=client.client_id)
        self.new_status_label.setText(f"已保存 {client.name} 的 {order_count} 份餐")
        QMessageBox.information(self, "保存成功", f"已新增客户“{client.name}”及 {order_count} 份订单。\n已自动保存到当前周目，并将在“订单管理与编辑”中打开该客户。")
        self.reset_form(); self.window.show_order_management_page(client.client_id)


class OrderManagerWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.storage = StorageManager(load_base_dir())
        self.current_db: Optional[WeekDatabase] = None
        self.setWindowTitle(APP_TITLE)
        self.resize(1460, 860)
        self.setMinimumSize(1100, 680)
        self._build_menu()
        self._build_pages()
        # Refresh immediately so saved week folders appear every time the app starts.
        self.show_week_selection()
        self.setStyleSheet(
            """
            QWidget { font-family: 'Microsoft YaHei', 'PingFang SC', Arial; font-size: 13px; }
            #pageTitle { font-size: 24px; font-weight: 700; }
            #metricCard { background: #F8FAFC; border: 1px solid #E2E8F0; border-radius: 10px; min-height: 88px; }
            #metricCaption { color: #475569; font-size: 12px; }
            #metricValue { font-size: 22px; font-weight: 700; color: #0F172A; }
            #warningLabel { background: #FFF7ED; border: 1px solid #FED7AA; color: #9A3412; padding: 9px; border-radius: 6px; }
            QPushButton { padding: 7px 12px; }
            QTreeWidget, QListWidget { border: 1px solid #CBD5E1; border-radius: 6px; }
            QHeaderView::section { background: #F1F5F9; padding: 7px; border: none; border-bottom: 1px solid #CBD5E1; font-weight: 600; }
            """
        )

    def _build_menu(self) -> None:
        file_menu = self.menuBar().addMenu("文件")
        import_action = QAction("导入新的原始 CSV", self)
        import_action.triggered.connect(self.import_new_week)
        choose_action = QAction("选择数据目录", self)
        choose_action.triggered.connect(self.change_data_folder)
        open_folder_action = QAction("打开数据目录", self)
        open_folder_action.triggered.connect(self.open_data_folder)
        export_action = QAction("导出当前周订单 CSV", self)
        export_action.triggered.connect(self.export_current_week)
        add_client_action = QAction("新增客户与订单", self)
        add_client_action.triggered.connect(self.show_add_client_orders_page)
        add_existing_order_action = QAction("编辑已有客户 / 添加订单", self)
        add_existing_order_action.triggered.connect(self.show_existing_client_orders_page)
        edit_data_action = QAction("编辑当前周全部订单信息", self)
        edit_data_action.triggered.connect(self.show_edit_data_page)
        file_menu.addAction(import_action)
        file_menu.addAction(choose_action)
        file_menu.addAction(open_folder_action)
        file_menu.addSeparator()
        file_menu.addAction(add_client_action)
        file_menu.addAction(add_existing_order_action)
        file_menu.addAction(edit_data_action)
        file_menu.addAction(export_action)

        week_menu = self.menuBar().addMenu("周目")
        back_action = QAction("返回周目列表", self)
        back_action.triggered.connect(self.show_week_selection)
        delete_action = QAction("删除当前周目", self)
        delete_action.triggered.connect(self.delete_current_week)
        week_menu.addAction(back_action)
        week_menu.addAction(delete_action)

    def _build_pages(self) -> None:
        self.stack = QStackedWidget()
        self.setCentralWidget(self.stack)
        self.selection_page = WeekSelectionPage(self)
        self.stack.addWidget(self.selection_page)

        management = QWidget()
        layout = QVBoxLayout(management)
        layout.setContentsMargins(0, 0, 0, 0)
        top = QHBoxLayout()
        top.setContentsMargins(14, 10, 14, 0)
        self.current_week_label = QLabel("未选择周目")
        self.current_week_label.setStyleSheet("font-weight: 700; font-size: 15px;")
        choose_week_button = QPushButton("切换周目")
        choose_week_button.clicked.connect(self.show_week_selection)
        export_button = QPushButton("导出订单 CSV")
        export_button.clicked.connect(self.export_current_week)
        top.addWidget(self.current_week_label)
        top.addStretch(1)
        top.addWidget(export_button)
        top.addWidget(choose_week_button)
        layout.addLayout(top)

        self.tabs = QTabWidget()
        self.overview_page = OverviewPage(self)
        self.date_page = DateViewPage(self)
        self.customer_page = CustomerViewPage(self)
        self.manual_page = ManualEntryPage(self)
        self.edit_page = EditDataPage(self)
        # Compatibility alias: the new-client form is embedded inside the unified
        # order-management page rather than presented as a separate top-level interface.
        self.add_client_orders_page = self.edit_page.add_orders_page
        self.tabs.addTab(self.overview_page, "本周概览")
        self.tabs.addTab(self.date_page, "按日期查看")
        self.tabs.addTab(self.customer_page, "按客户查看")
        self.tabs.addTab(self.manual_page, "管理员录入")
        self.tabs.addTab(self.edit_page, "订单管理与编辑")
        layout.addWidget(self.tabs, 1)
        self.stack.addWidget(management)

    def show_order_management_page(self, client_id: Optional[str] = None) -> None:
        if self.current_db is None:
            QMessageBox.information(self, "尚未选择周目", "请先打开一个周目，再管理订单。")
            return
        self.edit_page.show_editor_workspace(client_id)
        self.tabs.setCurrentWidget(self.edit_page)
        self.stack.setCurrentIndex(1)

    def show_add_client_orders_page(self) -> None:
        if self.current_db is None:
            QMessageBox.information(self, "尚未选择周目", "请先打开一个周目，再新增客户和订单。")
            return
        self.edit_page.show_new_client_workspace()
        self.tabs.setCurrentWidget(self.edit_page)
        self.stack.setCurrentIndex(1)

    def show_existing_client_orders_page(self) -> None:
        if self.current_db is None:
            QMessageBox.information(self, "尚未选择周目", "请先打开一个周目，再为已有客户添加订单。")
            return
        # Existing customer order additions are performed directly in the editable
        # customer table, using the currently selected customer when available.
        self.edit_page.show_existing_client_order_workspace(self.edit_page.current_client_id)
        self.tabs.setCurrentWidget(self.edit_page)
        self.stack.setCurrentIndex(1)

    def show_edit_data_page(self) -> None:
        self.show_order_management_page()

    # ----- folder and week selection -----
    def show_week_selection(self) -> None:
        self.current_db = None
        self.selection_page.refresh()
        self.stack.setCurrentWidget(self.selection_page)
        self.setWindowTitle(APP_TITLE)

    def open_selected_week(self) -> None:
        item = self.selection_page.week_list.currentItem()
        if item is None:
            QMessageBox.information(self, "尚未选择", "请选择一个周目，或先导入新的原始 CSV。")
            return
        self.open_week(str(item.data(Qt.ItemDataRole.UserRole)))

    def open_week(self, week_name: str) -> None:
        try:
            self.current_db = self.storage.load_week(week_name)
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            QMessageBox.critical(self, "打开失败", f"无法读取该周数据库：\n{exc}")
            return
        self.current_week_label.setText(f"当前周目：{self.current_db.week_name}")
        self.setWindowTitle(f"{APP_TITLE} · {self.current_db.week_name}")
        # Opening a week starts a fresh draft in the embedded new-customer form.
        self.edit_page.add_orders_page.prepare_for_open()
        self.stack.setCurrentIndex(1)
        self.refresh_data_views()

    def import_new_week(self) -> None:
        dialog = ImportWeekDialog(self)
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return
        assert dialog.csv_path is not None
        try:
            database = self.storage.import_week(dialog.csv_path, dialog.week_name)
        except (OSError, ValueError, FileExistsError) as exc:
            QMessageBox.critical(self, "导入失败", str(exc))
            return
        QMessageBox.information(
            self,
            "导入成功",
            f"已创建 {database.week_name}：\n客户 {len(database.clients)} 位，订单 {len(database.all_orders())} 份。\n\n"
            "请进入“管理员录入”补充身份、每份订单配送费和逐笔转账记录；配送费只需按客户填写一次，系统会同步到其全部订单。",
        )
        self.open_week(database.week_name)

    def delete_selected_week(self) -> None:
        item = self.selection_page.week_list.currentItem()
        if item is None:
            return
        week_name = str(item.data(Qt.ItemDataRole.UserRole))
        self._confirm_delete_week(week_name)

    def delete_current_week(self) -> None:
        if self.current_db is None:
            return
        self._confirm_delete_week(self.current_db.week_name)

    def _confirm_delete_week(self, week_name: str) -> None:
        answer = QMessageBox.question(
            self,
            "确认删除",
            f"确定要删除“{week_name}”吗？\n这会永久删除该周的 week.json、原始 CSV 备份和导出文件。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if answer == QMessageBox.StandardButton.Yes:
            try:
                self.storage.delete_week(week_name)
            except OSError as exc:
                QMessageBox.critical(self, "删除失败", str(exc))
                return
            self.show_week_selection()

    def change_data_folder(self) -> None:
        selected = QFileDialog.getExistingDirectory(self, "选择订单数据目录", str(self.storage.base_dir))
        if not selected:
            return
        self.storage = StorageManager(Path(selected))
        persist_base_dir(self.storage.base_dir)
        self.show_week_selection()

    def open_data_folder(self) -> None:
        self.storage.ensure_base_dir()
        QDesktopServices.openUrl(QUrl.fromLocalFile(str(self.storage.base_dir)))

    # ----- update and export -----
    def save_current_db(self) -> None:
        if self.current_db is None:
            return
        try:
            self.storage.save_week(self.current_db)
        except OSError as exc:
            QMessageBox.critical(self, "保存失败", f"无法保存数据库：\n{exc}")

    def refresh_data_views(
        self,
        except_page: Optional[QWidget] = None,
        select_manual_client_id: Optional[str] = None,
    ) -> None:
        if self.current_db is None:
            return
        self.current_db.recalculate_all()
        if self.overview_page is not except_page:
            self.overview_page.refresh()
        if self.date_page is not except_page:
            self.date_page.refresh()
        if self.customer_page is not except_page:
            self.customer_page.refresh()
        if self.manual_page is not except_page:
            self.manual_page.refresh(select_manual_client_id)
        # Both the existing-customer editor and the new-customer form are embedded
        # in edit_page, so there is only one unified workspace to update.
        if self.edit_page is not except_page:
            self.edit_page.refresh(select_manual_client_id)

    def export_current_week(self) -> None:
        if self.current_db is None:
            QMessageBox.information(self, "尚未选择周目", "请先打开一个周目。")
            return
        try:
            self.save_current_db()
            output = self.storage.export_orders_csv(self.current_db)
        except OSError as exc:
            QMessageBox.critical(self, "导出失败", str(exc))
            return
        QMessageBox.information(self, "导出完成", f"已导出：\n{output}")


def main() -> None:
    app = QApplication(sys.argv)
    app.setApplicationName(APP_TITLE)
    window = OrderManagerWindow()
    window.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
