//! A write-behind cache for tests/drive_cache.rs. It holds at most `capacity` keys back; a
//! put of another key when full first writes the oldest one to disk, a step of its own that
//! no caller asks for. With no capacity it writes back only on `flush`. It logs nothing.

use std::collections::{BTreeMap, VecDeque};

/// A seeded fault, for a test that the drive catches it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A write-back drops the held value instead of writing it.
    WriteBackLoses,
    /// `flush` writes every held key but the last.
    FlushSkipsLast,
}

#[derive(Clone, Debug, Default)]
pub struct Cache<K: Ord, V> {
    pub fault: Option<Fault>,
    capacity: Option<usize>,
    disk: BTreeMap<K, V>,
    held: BTreeMap<K, V>,
    /// The held keys, oldest first.
    order: VecDeque<K>,
}

impl<K: Ord + Clone, V: Clone> Cache<K, V> {
    /// A cache that writes back on its own once it holds `capacity` keys.
    pub fn write_behind(capacity: usize) -> Self {
        Cache {
            fault: None,
            capacity: Some(capacity),
            disk: BTreeMap::new(),
            held: BTreeMap::new(),
            order: VecDeque::new(),
        }
    }

    /// A cache that writes back only on `flush`.
    pub fn on_flush() -> Self {
        Cache {
            fault: None,
            capacity: None,
            disk: BTreeMap::new(),
            held: BTreeMap::new(),
            order: VecDeque::new(),
        }
    }

    pub fn put(&mut self, k: K, v: V) {
        let full = self.capacity.is_some_and(|c| self.held.len() >= c);
        if full && !self.held.contains_key(&k) {
            self.write_back_oldest();
        }
        if self.held.insert(k.clone(), v).is_none() {
            self.order.push_back(k);
        }
    }

    fn write_back_oldest(&mut self) {
        if let Some(k) = self.order.pop_front() {
            let v = self.held.remove(&k).expect("a held key");
            if self.fault != Some(Fault::WriteBackLoses) {
                self.disk.insert(k, v);
            }
        }
    }

    pub fn flush(&mut self) {
        let keep = usize::from(self.fault == Some(Fault::FlushSkipsLast));
        while self.order.len() > keep {
            self.write_back_oldest();
        }
    }

    /// What a restart would read.
    pub fn on_disk(&self, k: &K) -> Option<&V> {
        self.disk.get(k)
    }

    /// The write held back for `k`, if any.
    pub fn held(&self, k: &K) -> Option<&V> {
        self.held.get(k)
    }
}
