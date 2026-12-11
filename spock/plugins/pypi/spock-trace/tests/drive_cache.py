"""A write-behind cache: it holds at most ``capacity`` keys back, and a put of another key
when full first writes the oldest one to disk, a step of its own that no caller asks for.
With no capacity it writes back only on ``flush``. It logs nothing."""

from collections import OrderedDict

WRITE_BACK_LOSES = "write_back_loses"
FLUSH_SKIPS_LAST = "flush_skips_last"


class Cache:
    def __init__(self, capacity=None, fault=None):
        self.capacity, self.fault = capacity, fault
        self.disk = {}
        self.held = OrderedDict()  # oldest first

    def put(self, k, v):
        full = self.capacity is not None and len(self.held) >= self.capacity
        if full and k not in self.held:
            self._write_back_oldest()
        self.held[k] = v

    def _write_back_oldest(self):
        if self.held:
            k, v = self.held.popitem(last=False)
            if self.fault != WRITE_BACK_LOSES:
                self.disk[k] = v

    def flush(self):
        keep = 1 if self.fault == FLUSH_SKIPS_LAST else 0
        while len(self.held) > keep:
            self._write_back_oldest()
