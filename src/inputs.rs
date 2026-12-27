//! A bundle contains data only. Replaying compares complete byte sequences
//! before reconstructing the typed claim in a fresh Lean build.
use crate::{Error, PROFILE, Result, lean, sha256};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    fs,
    io::Read,
    path::{Component, Path, PathBuf},
};

pub(crate) const MAX_INPUT: u64 = 64 * 1024;
pub(crate) const MAX_CERT: u64 = 1 << 20;

pub fn read(path: &Path) -> Result<String> {
    read_limited(path, MAX_INPUT)
}

pub(crate) fn read_limited(path: &Path, limit: u64) -> Result<String> {
    let meta = path.symlink_metadata()?;
    if !meta.is_file() {
        return Err(Error::new(
            "unsafe-path",
            "expected a regular, non-symlink input",
        ));
    }
    let mut data = Vec::new();
    fs::File::open(path)?
        .take(limit + 1)
        .read_to_end(&mut data)?;
    if data.len() as u64 > limit {
        return Err(Error::new("input-limit", format!("exceeded {limit} bytes")));
    }
    String::from_utf8(data).map_err(|_| Error::new("invalid-utf8", "input must be UTF-8"))
}

// Only paths relative to a caller-selected root may come from data.
pub fn beneath(root: &Path, relative: &Path) -> Result<PathBuf> {
    let mut path = root.to_path_buf();
    for component in relative.components() {
        let Component::Normal(part) = component else {
            return Err(Error::new(
                "unsafe-path",
                "expected a path below the input root",
            ));
        };
        path.push(part);
        if path.symlink_metadata()?.is_symlink() {
            return Err(Error::new("unsafe-path", "symlink in data-supplied path"));
        }
    }
    Ok(path)
}

#[derive(Serialize, Deserialize, Clone)]
#[serde(rename_all = "kebab-case")]
enum Root {
    WorkingDirectory,
    BundleParent,
}

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct References {
    root: Root,
    source: PathBuf,
    spec: PathBuf,
}

impl References {
    fn new(root: Root, base: &Path, src: &Path, spec: &Path) -> Option<Self> {
        let base = base.canonicalize().ok()?;
        let relative = |path: &Path| {
            let rel = path
                .canonicalize()
                .ok()?
                .strip_prefix(&base)
                .ok()?
                .to_owned();
            beneath(&base, &rel).ok()?;
            Some(rel)
        };
        Some(Self {
            root,
            source: relative(src)?,
            spec: relative(spec)?,
        })
    }

    fn resolve(&self, bundle: &Path) -> Result<Snapshot> {
        let root = match self.root {
            Root::WorkingDirectory => std::env::current_dir()?,
            Root::BundleParent => bundle
                .canonicalize()?
                .parent()
                .ok_or_else(|| Error::new("unsafe-path", "bundle needs a parent directory"))?
                .to_owned(),
        };
        Snapshot::load(&beneath(&root, &self.source)?, &beneath(&root, &self.spec)?)
    }
}

pub(crate) fn valid_module(name: &str) -> bool {
    // All three Lean contract readers require the exact file name and
    // mode "strict-module". The host's JS loader is not consulted.
    let Some(stem) = name
        .strip_suffix(".mjs")
        .or_else(|| name.strip_suffix(".js"))
    else {
        return false;
    };
    valid_stem(stem)
}

pub(crate) fn valid_json_module(name: &str) -> bool {
    name.strip_suffix(".json").is_some_and(valid_stem)
}

fn valid_stem(stem: &str) -> bool {
    !stem.is_empty()
        && stem
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"._-$".contains(&c))
}

#[derive(Clone)]
pub struct Snapshot {
    pub module: String,
    pub source: String,
    pub spec: String,
    pub paths: Option<References>,
}

impl Snapshot {
    pub fn load(src: &Path, spec: &Path) -> Result<Self> {
        let name = src
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| Error::new("unsafe-path", "invalid module name"))?;
        if !valid_module(name) || spec.extension().is_none_or(|s| s != "json") {
            return Err(Error::new(
                "unsupported-extension",
                "expected an ASCII .js or .mjs file and a JSON module contract",
            ));
        }
        Ok(Self {
            module: name.into(),
            source: read(src)?,
            spec: read(spec)?,
            paths: References::new(Root::WorkingDirectory, Path::new("."), src, spec),
        })
    }

    pub fn for_bundle(src: &Path, spec: &Path, bundle: Option<&Path>) -> Result<Self> {
        let mut input = Self::load(src, spec)?;
        if input.paths.is_none()
            && let Some(parent) = bundle.and_then(Path::parent)
        {
            input.paths = References::new(Root::BundleParent, parent, src, spec);
        }
        Ok(input)
    }

    pub fn summary(&self) -> Value {
        json!({
            "module": self.module, "mode": "strict-module",
            "source": {"bytes": self.source.len(), "sha256": sha256(&self.source)},
            "spec": {"bytes": self.spec.len(), "sha256": sha256(&self.spec)},
        })
    }
}

// Select the checker in the driver before decoding the bundle. The
// expected identity is never inferred from untrusted certificate data.
pub(crate) struct Identity {
    pub profile: &'static str,
    pub model: String,
    pub goal: &'static str,
}

impl Identity {
    pub(crate) fn m1() -> Self {
        Self {
            profile: PROFILE,
            model: lean::model_id(),
            goal: lean::GOAL,
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Certificate {
    schema: String,
    profile: String,
    toolchain: String,
    model: String,
    goal: String,
    source_sha256: String,
    contract_sha256: String,
    module: String,
    paths: Option<References>,
    tickets: Vec<Value>,
}

impl Certificate {
    fn new(input: &Snapshot, tickets: &[Value], id: Identity) -> Self {
        Self {
            schema: "js-lean.certificate/1".into(),
            profile: id.profile.into(),
            toolchain: lean::TOOLCHAIN.trim().into(),
            model: id.model,
            goal: id.goal.into(),
            source_sha256: sha256(&input.source),
            contract_sha256: sha256(&input.spec),
            module: input.module.clone(),
            paths: input.paths.clone(),
            tickets: tickets.to_vec(),
        }
    }
}

pub fn save(dir: &Path, input: &Snapshot, tickets: &[Value]) -> Result<String> {
    save_with(dir, input, tickets, Identity::m1())
}

pub(crate) fn save_with(
    dir: &Path,
    input: &Snapshot,
    tickets: &[Value],
    id: Identity,
) -> Result<String> {
    let cert = serde_json::to_string_pretty(&Certificate::new(input, tickets, id))? + "\n";
    let digest = sha256(&cert);
    // Never overwrite a previous proof. The manifest is published last.
    fs::create_dir(dir)?;
    fs::write(dir.join("source.mjs"), &input.source)?;
    fs::write(dir.join("contract.json"), &input.spec)?;
    fs::write(dir.join("certificate.json"), cert)?;
    Ok(digest)
}

pub fn load(
    dir: &Path,
    overrides: Option<(&Path, &Path)>,
) -> Result<(Snapshot, Vec<Value>, String)> {
    load_with(dir, overrides, Identity::m1())
}

pub(crate) fn load_with(
    dir: &Path,
    overrides: Option<(&Path, &Path)>,
    id: Identity,
) -> Result<(Snapshot, Vec<Value>, String)> {
    if !dir.symlink_metadata()?.is_dir() || fs::read_dir(dir)?.count() != 3 {
        return Err(Error::new(
            "invalid-bundle",
            "expected only certificate.json, source.mjs and contract.json",
        ));
    }
    let text = read_limited(&dir.join("certificate.json"), MAX_CERT)?;
    let cert: Certificate = serde_json::from_str(&text)?;
    if !valid_module(&cert.module) {
        return Err(Error::new("invalid-bundle", "invalid module name"));
    }
    let stored = Snapshot {
        module: cert.module.clone(),
        source: read(&dir.join("source.mjs"))?,
        spec: read(&dir.join("contract.json"))?,
        paths: cert.paths.clone(),
    };
    // Canonical comparison rejects a changed model, goal or metadata, duplicate
    // nested keys and stale input hashes. Tickets still require a kernel proof.
    if serde_json::to_string_pretty(&Certificate::new(&stored, &cert.tickets, id))? + "\n" != text {
        return Err(Error::new(
            "certificate-mismatch",
            "invalid model, goal, input digest or encoding",
        ));
    }
    // A bundle must never silently substitute its own copies for the current inputs.
    let input = if let Some((src, spec)) = overrides {
        Snapshot::load(src, spec)?
    } else if let Some(paths) = &stored.paths {
        paths.resolve(dir)?
    } else {
        return Err(Error::new(
            "inputs-required",
            "pass --source MODULE --spec CONTRACT.json to compare the current inputs",
        ));
    };
    if input.module != stored.module || input.source != stored.source || input.spec != stored.spec {
        return Err(Error::new(
            "input-mismatch",
            "source, module name or contract changed",
        ));
    }
    Ok((stored, cert.tickets, sha256(&text)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> Result<Snapshot> {
        Snapshot::load(
            Path::new("examples/guarded.mjs"),
            Path::new("examples/guarded.spec.json"),
        )
    }

    fn alternate() -> Identity {
        Identity {
            profile: "pure-values-v2",
            model: sha256("test model"),
            goal: "CheckedValues.module_claims",
        }
    }

    #[test]
    fn supported_module_names() {
        for name in ["module.js", "module.mjs", "a.b.js", "_$.js", "x-y.mjs"] {
            assert!(valid_module(name));
        }
        for name in [
            ".js", ".mjs", "x.cjs", "x.ts", "x.js.map", "x.JS", "../x.js", "a b.js",
        ] {
            assert!(!valid_module(name));
        }
    }

    #[test]
    fn m1_default_matches_explicit_checker() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let legacy = dir.path().join("legacy");
        let explicit = dir.path().join("explicit");
        let input = fixture()?;
        let tickets = [json!({"name":"quotient", "bound":128})];
        let id = Identity {
            profile: PROFILE,
            model: lean::model_id(),
            goal: lean::GOAL,
        };
        assert_eq!(
            save(&legacy, &input, &tickets)?,
            save_with(&explicit, &input, &tickets, id)?
        );
        for file in ["source.mjs", "contract.json", "certificate.json"] {
            assert_eq!(fs::read(legacy.join(file))?, fs::read(explicit.join(file))?);
        }
        assert_eq!(load(&explicit, None)?.1, tickets);
        assert!(load_with(&legacy, None, alternate()).is_err());
        Ok(())
    }

    #[test]
    fn opaque_tickets_require_the_selected_checker() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let bundle = dir.path().join("proof");
        let input = fixture()?;
        // Storage is opaque. These data still need a separate kernel check.
        let tickets = [
            json!({"verdict":"unknown", "details":{"reason":"prototype"}}),
            json!({"verdict":"refuted", "units":[55296]}),
        ];
        let digest = save_with(&bundle, &input, &tickets, alternate())?;
        assert!(save(&bundle, &input, &[]).is_err());
        let (snapshot, stored, hash) = load_with(&bundle, None, alternate())?;
        assert_eq!(snapshot.summary(), input.summary());
        assert_eq!(stored, tickets);
        assert_eq!(digest, hash);
        assert!(load(&bundle, None).is_err());
        for other in [
            Identity {
                profile: PROFILE,
                ..alternate()
            },
            Identity {
                model: lean::model_id(),
                ..alternate()
            },
            Identity {
                goal: lean::GOAL,
                ..alternate()
            },
        ] {
            assert_eq!(
                load_with(&bundle, None, other).err().unwrap().code,
                "certificate-mismatch"
            );
        }
        let manifest = bundle.join("certificate.json");
        let raw = read(&manifest)?;
        for invalid in [
            raw.trim_end().to_string(),
            raw.replace(r#""reason":"#, r#""reason":"extra","reason":"#),
        ] {
            fs::write(&manifest, invalid)?;
            assert_eq!(
                load_with(&bundle, None, alternate()).err().unwrap().code,
                "certificate-mismatch"
            );
        }
        Ok(())
    }

    #[test]
    fn alternate_certificate_uses_the_same_byte_limit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let bundle = dir.path().join("proof");
        let input = fixture()?;
        let empty = Certificate::new(&input, &[json!("")], alternate());
        let overhead = serde_json::to_vec_pretty(&empty)?.len() + 1;
        let tickets = [json!("x".repeat(MAX_CERT as usize - overhead))];
        save_with(&bundle, &input, &tickets, alternate())?;
        let manifest = bundle.join("certificate.json");
        assert_eq!(manifest.metadata()?.len(), MAX_CERT);
        assert_eq!(load_with(&bundle, None, alternate())?.1, tickets);
        fs::File::options()
            .write(true)
            .open(manifest)?
            .set_len(MAX_CERT + 1)?;
        assert_eq!(
            load_with(&bundle, None, alternate()).err().unwrap().code,
            "input-limit"
        );
        Ok(())
    }
}
