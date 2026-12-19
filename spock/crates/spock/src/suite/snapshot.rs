//! Capture imports through the loader's own reader. Never reopen a source
//! after checking to explain a finding about potentially different bytes.
use std::{cell::RefCell, collections::BTreeMap, io, sync::Arc};

use sha2::{Digest, Sha256};
use spock_syntax::{Disk, FileIdentity, FileIdentityError, Files, SourceRoot};

#[derive(Default)]
pub(crate) struct Reader(RefCell<BTreeMap<String, Arc<str>>>);

impl Files for Reader {
    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        Disk.identity(path)
    }

    fn read(&self, path: &str) -> Result<String, String> {
        let source = Disk.read(path)?;
        self.0.borrow_mut().insert(path.to_owned(), Arc::from(source.as_str()));
        Ok(source)
    }
}

pub(crate) struct Snapshot {
    pub(crate) root: SourceRoot,
    pub(crate) files: BTreeMap<String, Arc<str>>,
}

impl Reader {
    pub(crate) fn finish(self, root: SourceRoot, entry: &str, source: Arc<str>) -> Snapshot {
        let mut files = self.0.into_inner();
        files.insert(entry.to_owned(), source);
        Snapshot { root, files }
    }
}

#[derive(Clone, serde::Serialize)]
pub(crate) struct Digests {
    pub(crate) files: BTreeMap<String, String>,
    pub(crate) graph: String,
}

impl Snapshot {
    pub(crate) fn digests(&self) -> io::Result<Digests> {
        let cwd = std::env::current_dir()?;
        let root = SourceRoot::new(cwd.join(self.root.dir()));
        let mut sources = BTreeMap::new();
        let mut hashes = BTreeMap::new();
        for (path, source) in &self.files {
            let path = cwd.join(path);
            let absolute = FileIdentity::lexical(
                path.to_str().ok_or_else(|| io::Error::other("non-UTF-8 source path"))?,
            );
            let name = absolute
                .path()
                .strip_prefix(root.dir())
                .ok()
                .and_then(|p| p.to_str())
                .filter(|name| !name.is_empty())
                .ok_or_else(|| io::Error::other("source outside root"))?
                .replace(std::path::MAIN_SEPARATOR, "/");
            if sources.insert(name.clone(), source.as_ref()).is_some() {
                return Err(io::Error::other("duplicate diagnostic source path"));
            }
            hashes.insert(name, format!("{:x}", Sha256::digest(source.as_bytes())));
        }
        // The evidence collector hashes compact, sorted JSON with Python's
        // ensure_ascii. Escape non-ASCII scalars as UTF-16 code units.
        let encoded = serde_json::to_string(&sources)?;
        let mut graph = Sha256::new();
        let mut start = 0;
        for (offset, c) in encoded.char_indices().filter(|(_, c)| *c >= '\u{7f}') {
            graph.update(&encoded.as_bytes()[start..offset]);
            for unit in c.encode_utf16(&mut [0; 2]) {
                graph.update(format!("\\u{unit:04x}"));
            }
            start = offset + c.len_utf8();
        }
        graph.update(&encoded.as_bytes()[start..]);
        Ok(Digests { files: hashes, graph: format!("{:x}", graph.finalize()) })
    }
}
