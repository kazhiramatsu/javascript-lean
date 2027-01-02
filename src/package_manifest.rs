//! Input boundary for a package of strict ECMAScript modules.
//!
//! Node's package rules give "exports" precedence over "main" and resolve its
//! targets as relative URLs. Here only explicit subpaths and local filenames
//! are supported. No URL decoding, extension inference or package lookup.
//! <https://nodejs.org/api/packages.html#path-rules-and-validation-for-export-targets>
//! <https://docs.npmjs.com/cli/v11/configuring-npm/package-json#directoriesbin>
use crate::{Error, Result, inputs};
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{Error as _, MapAccess, SeqAccess, Visitor},
};
use serde_json::{Map, Value};
use std::{
    collections::BTreeMap,
    fmt, fs,
    path::{Path, PathBuf},
    result::Result as StdResult,
};

const MANIFEST: &str = "package.json";
const CONTRACT: &str = ".contract.json";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Snapshot {
    pub manifest: String,
    // Root-relative path, exact source, exact adjacent contract, in path order.
    pub files: Vec<(String, String, String)>,
}

fn invalid(message: impl Into<String>) -> Error {
    Error::new("invalid-package", message)
}

// Deserialize every nested JSON value through the same visitor. Deserializing
// directly into Value would discard earlier occurrences of a duplicate key,
// including aliases written with different JSON escape sequences.
struct Unique(Value);
struct UniqueVisitor;

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> StdResult<Self, D::Error> {
        d.deserialize_any(UniqueVisitor).map(Self)
    }
}

impl<'de> Visitor<'de> for UniqueVisitor {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("JSON with unique object keys")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut input: A) -> StdResult<Value, A::Error> {
        let mut object = Map::new();
        while let Some(key) = input.next_key::<String>()? {
            if object.contains_key(&key) {
                return Err(A::Error::custom(format!("duplicate JSON key {key:?}")));
            }
            object.insert(key, input.next_value::<Unique>()?.0);
        }
        Ok(Value::Object(object))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut input: A) -> StdResult<Value, A::Error> {
        let mut array = Vec::new();
        while let Some(item) = input.next_element::<Unique>()? {
            array.push(item.0);
        }
        Ok(Value::Array(array))
    }

    fn visit_bool<E>(self, x: bool) -> StdResult<Value, E> {
        Ok(Value::Bool(x))
    }
    fn visit_unit<E>(self) -> StdResult<Value, E> {
        Ok(Value::Null)
    }
    fn visit_i64<E>(self, x: i64) -> StdResult<Value, E> {
        Ok(x.into())
    }
    fn visit_u64<E>(self, x: u64) -> StdResult<Value, E> {
        Ok(x.into())
    }
    fn visit_f64<E>(self, x: f64) -> StdResult<Value, E> {
        Ok(x.into())
    }
    fn visit_str<E>(self, x: &str) -> StdResult<Value, E> {
        Ok(x.into())
    }
}

fn object(raw: &str, file: &str) -> Result<Map<String, Value>> {
    match serde_json::from_str::<Unique>(raw).map_err(|e| invalid(format!("{file}: {e}")))? {
        Unique(Value::Object(map)) => Ok(map),
        _ => Err(invalid(format!("{file} must contain a JSON object"))),
    }
}

fn metadata(manifest: &Map<String, Value>) -> Result<()> {
    if manifest
        .get("name")
        .and_then(Value::as_str)
        .is_none_or(|s| s.trim().is_empty())
    {
        return Err(invalid("package.json requires a nonempty string name"));
    }
    if manifest.get("type").and_then(Value::as_str) != Some("module") {
        return Err(invalid("package.json must declare type module"));
    }
    if manifest.contains_key("bin")
        || manifest
            .get("directories")
            .and_then(|dirs| dirs.get("bin"))
            .is_some()
    {
        return Err(invalid("package executables are unsupported"));
    }
    if manifest.contains_key("imports") {
        return Err(invalid("package imports maps are unsupported"));
    }
    for field in ["dependencies", "peerDependencies", "optionalDependencies"] {
        if let Some(v) = manifest.get(field)
            && !v.as_object().is_some_and(Map::is_empty)
        {
            return Err(invalid(format!("unsupported runtime {field}")));
        }
    }
    for field in ["bundleDependencies", "bundledDependencies"] {
        if let Some(v) = manifest.get(field)
            && v.as_bool() != Some(false)
            && !v.as_array().is_some_and(Vec::is_empty)
        {
            return Err(invalid(format!("unsupported runtime {field}")));
        }
    }
    Ok(())
}

// Check the original spelling before any filesystem normalization.
fn segment(s: &str) -> bool {
    !matches!(s, "" | "." | "..")
        && !s.eq_ignore_ascii_case(".git")
        && !s.eq_ignore_ascii_case("node_modules")
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.$-".contains(&b))
}

fn module(path: &str) -> bool {
    let mut parts = path.rsplit('/');
    inputs::valid_module(parts.next().unwrap_or_default())
        && parts.all(|s| segment(s) && !s.eq_ignore_ascii_case(MANIFEST))
}

fn export(s: &Snapshot, key: &str, value: &Value) -> Result<(String, String)> {
    if key != "."
        && !key
            .strip_prefix("./")
            .is_some_and(|k| k.split('/').all(segment))
    {
        return Err(invalid(format!("unsupported exports key {key:?}")));
    }
    let file = value
        .as_str()
        .and_then(|v| v.strip_prefix("./"))
        .filter(|file| module(file))
        .ok_or_else(|| {
            invalid(format!(
                "exports {key:?} requires an explicit ./ JavaScript file"
            ))
        })?;
    if s.files
        .binary_search_by(|(name, _, _)| name.as_str().cmp(file))
        .is_err()
    {
        return Err(invalid(format!("missing export target {file:?}")));
    }
    Ok((key.to_owned(), file.to_owned()))
}

fn limit(total: u64) -> Result<()> {
    if total > inputs::MAX_CERT {
        return Err(Error::new(
            "input-limit",
            "package snapshot exceeds one MiB",
        ));
    }
    Ok(())
}

fn input_size(text: &str) -> Result<()> {
    if text.len() as u64 > inputs::MAX_INPUT {
        return Err(Error::new("input-limit", "package input exceeds 64 KiB"));
    }
    Ok(())
}

// A sorted replay list must describe a possible directory tree. Neither a
// module nor its adjacent contract can simultaneously be a directory.
fn has_children(s: &Snapshot, path: &str) -> bool {
    let first = s.files.partition_point(|(file, _, _)| file.as_str() < path);
    s.files
        .get(first)
        .is_some_and(|(file, _, _)| file.starts_with(path))
}

/// Replay validates only the embedded bytes. Never resolve certificate paths
/// against the verifier's working directory or consult a host module loader.
pub(crate) fn validate(s: &Snapshot) -> Result<Vec<(String, String)>> {
    input_size(&s.manifest)?;
    let manifest = object(&s.manifest, MANIFEST)?;
    metadata(&manifest)?;
    if s.files.is_empty() || !s.files.is_sorted_by(|a, b| a.0 < b.0) {
        return Err(invalid(
            "expected distinct modules in strictly increasing path order",
        ));
    }
    let mut bytes = s.manifest.len() as u64;
    for (name, source, contract) in &s.files {
        input_size(name)?;
        input_size(source)?;
        input_size(contract)?;
        bytes += (name.len() + source.len() + contract.len()) as u64;
        limit(bytes)?;
        if !module(name)
            || has_children(s, &format!("{name}/"))
            || has_children(s, &format!("{name}{CONTRACT}/"))
        {
            return Err(Error::new(
                "unsafe-path",
                format!("invalid module path {name:?}"),
            ));
        }
        object(contract, &format!("{name}{CONTRACT}"))?;
    }
    limit(serde_json::to_vec(s)?.len() as u64)?;
    let mut exports = match manifest.get("exports") {
        Some(value @ Value::String(_)) => vec![export(s, ".", value)?],
        Some(Value::Object(map)) if !map.is_empty() => map
            .iter()
            .map(|(key, value)| export(s, key, value))
            .collect::<Result<Vec<_>>>()?,
        _ => {
            return Err(invalid(
                "expected a direct export or a nonempty subpath map",
            ));
        }
    };
    exports.sort_unstable();
    Ok(exports)
}

// Ignore inert package data, but do not silently certify packages with
// unsupported source languages, native loaders or executable sidecars.
fn unsupported(entry: &fs::DirEntry, lower: &str) -> Result<bool> {
    const EXTENSIONS: &[&str] = &[
        "cjs",
        "node",
        "wasm",
        "ts",
        "mts",
        "cts",
        "tsx",
        "jsx",
        "mjsx",
        "cjsx",
        "jsm",
        "es",
        "es6",
        "coffee",
        "litcoffee",
        "sh",
        "bash",
        "zsh",
        "ps1",
        "cmd",
        "bat",
        "com",
        "exe",
        "dll",
        "so",
        "dylib",
        "py",
        "rb",
    ];
    let extension = lower.rsplit_once('.').map_or("", |(_, ext)| ext);
    if EXTENSIONS.contains(&extension) || lower == "binding.gyp" {
        return Ok(true);
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        Ok(entry.metadata()?.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    {
        let _ = entry;
        Ok(false)
    }
}

fn read(root: &Path, name: &str) -> Result<String> {
    inputs::beneath(root, Path::new(name))
        .and_then(|path| inputs::read(&path))
        .map_err(|err| Error::new(&err.code, format!("{name}: {}", err.message)))
}

#[derive(Default)]
struct Pair {
    source: Option<String>,
    contract: Option<String>,
}

/// Scan the actual tree, including private modules. Exclude only .git and
/// node_modules directories. These are not package-owned module roots.
pub(crate) fn discover(root: &Path) -> Result<Snapshot> {
    // Drop trailing separators and "." before lstat so "link/" cannot make a
    // symlink to a directory look like the directory itself.
    let root: PathBuf = root.components().collect();
    if !root.symlink_metadata()?.is_dir() {
        return Err(Error::new(
            "unsafe-path",
            "expected a non-symlink package directory",
        ));
    }
    let manifest = read(&root, MANIFEST)?;
    let mut bytes = manifest.len() as u64;
    let mut pairs = BTreeMap::<String, Pair>::new();
    let mut pending = vec![String::new()];
    while let Some(dir) = pending.pop() {
        let directory = inputs::beneath(&root, Path::new(&dir))?;
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| Error::new("unsafe-path", "package paths must be UTF-8"))?;
            let relative = format!("{dir}{name}");
            if !kind.is_file() && !kind.is_dir() {
                return Err(Error::new(
                    "unsafe-path",
                    format!("symlink or special file {relative:?}"),
                ));
            }
            if name.eq_ignore_ascii_case(MANIFEST) {
                if relative == MANIFEST && kind.is_file() {
                    continue;
                }
                return Err(invalid(format!("unexpected package scope {relative:?}")));
            }
            if kind.is_dir() {
                if matches!(name.as_str(), ".git" | "node_modules") {
                    continue;
                }
                if !segment(&name) {
                    return Err(Error::new(
                        "unsafe-path",
                        format!("invalid directory {relative:?}"),
                    ));
                }
                pending.push(format!("{relative}/"));
                continue;
            }
            let lower = name.to_ascii_lowercase();
            let (file, is_contract) = if let Some(file) = relative.strip_suffix(CONTRACT) {
                (file, true)
            } else if lower.ends_with(".mjs") || lower.ends_with(".js") {
                (relative.as_str(), false)
            } else {
                if lower.ends_with(CONTRACT) || unsupported(&entry, &lower)? {
                    return Err(Error::new(
                        "unsupported-extension",
                        format!("unsupported input {relative:?}"),
                    ));
                }
                continue;
            };
            if !module(file) {
                return Err(Error::new(
                    "unsafe-path",
                    format!("invalid module path {file:?}"),
                ));
            }
            let pair = pairs.entry(file.to_owned()).or_default();
            if pair.source.is_none() && pair.contract.is_none() {
                bytes += file.len() as u64;
            }
            let data = read(&root, &relative)?;
            bytes += data.len() as u64;
            limit(bytes)?;
            let dest = if is_contract {
                &mut pair.contract
            } else {
                &mut pair.source
            };
            if dest.replace(data).is_some() {
                return Err(invalid(format!("duplicate input {relative:?}")));
            }
        }
    }
    let mut files = Vec::with_capacity(pairs.len());
    for (file, pair) in pairs {
        let source = pair
            .source
            .ok_or_else(|| invalid(format!("orphan contract {file}{CONTRACT}")))?;
        let contract = pair
            .contract
            .ok_or_else(|| invalid(format!("missing contract {file}{CONTRACT}")))?;
        files.push((file, source, contract));
    }
    let snapshot = Snapshot { manifest, files };
    validate(&snapshot)?;
    Ok(snapshot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    const BASIC: &str = r#"{"name":"example","type":"module","exports":"./index.js"}"#;

    fn sample() -> Snapshot {
        Snapshot {
            manifest: BASIC.into(),
            files: vec![(
                "index.js".into(),
                "export function val() { return 1n; }".into(),
                "{}".into(),
            )],
        }
    }

    fn fixture() -> Result<tempfile::TempDir> {
        let dir = tempfile::tempdir()?;
        let data = sample();
        fs::write(dir.path().join(MANIFEST), data.manifest)?;
        for (name, source, contract) in data.files {
            fs::write(dir.path().join(&name), source)?;
            fs::write(dir.path().join(format!("{name}{CONTRACT}")), contract)?;
        }
        Ok(dir)
    }

    #[test]
    fn discovery_keeps_private_modules_and_exact_bytes() -> Result<()> {
        let dir = fixture()?;
        let root = dir.path();
        assert_eq!(discover(root)?, sample());
        assert_eq!(
            validate(&sample())?,
            [(".".to_owned(), "index.js".to_owned())]
        );
        let manifest = r#"{
            "name":"@scope/pkg","type":"module",
            "exports":{"./z":"./$src/v.1/02-x.mjs","./a":"./index.js","./alias":"./index.js"},
            "dependencies":{}, "bundleDependencies":false,"bundledDependencies":[],
            "scripts":{"test":"never invoked"}, "devDependencies":{"testing-tool":"^1.0.0"},
            "metadata":[true, null, -1.2, 8, -3]
        }
"#;
        fs::write(root.join(MANIFEST), manifest)?;
        fs::create_dir_all(root.join("$src/v.1"))?;
        let source = "// 文字列\r\nexport function count() { return 0n; }\r\n";
        let contract = "{ \"mode\": \"strict-module\" }\n";
        for name in ["private.js", "$src/v.1/02-x.mjs"] {
            fs::write(root.join(name), source)?;
            fs::write(root.join(format!("{name}{CONTRACT}")), contract)?;
        }
        for ignored in ["node_modules", ".git", "$src/node_modules", "$src/.git"] {
            let skipped = root.join(ignored);
            fs::create_dir_all(&skipped)?;
            fs::write(skipped.join("unverified.cjs"), "")?;
            fs::write(skipped.join(MANIFEST), "ignored")?;
        }
        fs::write(root.join("README.md"), "package metadata")?;
        let data = discover(root)?;
        assert_eq!(data.manifest, manifest);
        assert_eq!(data.files.len(), 3);
        assert_eq!(
            data.files[0],
            ("$src/v.1/02-x.mjs".into(), source.into(), contract.into())
        );
        assert_eq!(data.files[1], sample().files[0]);
        assert_eq!(data.files[2].0, "private.js");
        assert_eq!(
            validate(&data)?,
            [
                ("./a".to_owned(), "index.js".to_owned()),
                ("./alias".to_owned(), "index.js".to_owned()),
                ("./z".to_owned(), "$src/v.1/02-x.mjs".to_owned()),
            ]
        );
        let saved = serde_json::to_string(&data)?;
        assert_eq!(serde_json::from_str::<Snapshot>(&saved)?, data);
        let mut extra = serde_json::to_value(&data)?;
        extra["root"] = json!("outside");
        assert!(serde_json::from_value::<Snapshot>(extra).is_err());
        Ok(())
    }

    #[test]
    fn duplicate_keys_in_any_json_object_are_rejected() {
        let mut s = sample();
        for raw in [
            r#"{"name":"a","name":"b","type":"module","exports":"./index.js"}"#,
            r#"{"name":"a","type":"module","exports":{".":"./bad.js","\u002e":"./index.js"}}"#,
            r#"{"name":"a","type":"module","exports":"./index.js","x":[{"a":1,"\u0061":2}]}"#,
        ] {
            s.manifest = raw.into();
            assert!(
                validate(&s)
                    .unwrap_err()
                    .message
                    .contains("duplicate JSON key")
            );
        }
        s.manifest = BASIC.into();
        s.files[0].2 = r#"{"functions":[{"x":1,"x":2}]}"#.into();
        assert!(validate(&s).is_err());
    }

    #[test]
    fn reject_unsupported_manifest_semantics() -> Result<()> {
        for field in ["name", "type", "exports"] {
            let mut manifest = object(BASIC, MANIFEST)?;
            manifest.remove(field);
            let mut s = sample();
            s.manifest = serde_json::to_string(&manifest)?;
            assert!(validate(&s).is_err(), "missing {field}");
        }
        for (field, value) in [
            ("name", json!("   ")),
            ("name", json!(1)),
            ("type", json!("commonjs")),
            ("bin", json!("index.js")),
            ("directories", json!({"bin":"tools"})),
            ("imports", json!({"#m":"./index.js"})),
            ("dependencies", json!({"other":"1"})),
            ("optionalDependencies", json!({"optional":"1"})),
            ("peerDependencies", json!({"host":"*"})),
            ("bundleDependencies", json!(true)),
            ("bundledDependencies", json!(["x"])),
            ("dependencies", json!(null)),
            ("exports", json!(null)),
            ("exports", json!({})),
            ("exports", json!({"import":"./index.js"})),
            ("exports", json!({".":{"default":"./index.js"}})),
            ("exports", json!({".":"./index.js","node":"./index.js"})),
            ("exports", json!(["./index.js"])),
            ("exports", json!({"./*":"./index.js"})),
            ("exports", json!({"./":"./index.js"})),
            ("exports", json!({"./x/../y":"./index.js"})),
            ("exports", json!({"./x":null})),
            ("exports", json!("index.js")),
            ("exports", json!("./missing.js")),
            ("exports", json!("./index.js?mode=1")),
        ] {
            let mut manifest = object(BASIC, MANIFEST)?;
            manifest.insert(field.into(), value);
            let mut s = sample();
            s.manifest = serde_json::to_string(&manifest)?;
            assert!(validate(&s).is_err(), "{}", s.manifest);
        }
        Ok(())
    }

    #[test]
    fn replay_checks_every_path_and_the_wire_size() {
        for path in [
            "",
            "a//file.js",
            "index.js/other.js",
            "index.js.contract.json/other.js",
            "package.json/x.js",
            "../mod.js",
            "./mod.js",
            "dir/./file.js",
            "/absolute.js",
            r"windows\name.js",
            "bad name.js",
            "é.js",
            "a%2fb.js",
            ".js",
            "a.MJS",
            ".git/x.js",
            "lib/node_modules/a.js",
            "NODE_MODULES/b.js",
            "x.cjs",
            "x.mjs#t",
        ] {
            let mut s = sample();
            s.files.push((path.into(), "".into(), "{}".into()));
            s.files.sort_unstable();
            assert!(validate(&s).is_err(), "{path:?}");
        }
        let mut s = sample();
        s.files.push(s.files[0].clone());
        assert!(validate(&s).is_err());
        s.files[1].0 = "a.js".into();
        assert!(validate(&s).is_err());
        s.files.clear();
        assert!(validate(&s).is_err());

        let mut s = sample();
        s.files[0].1 = "a".repeat(inputs::MAX_INPUT as usize);
        assert!(validate(&s).is_ok());
        s.files[0].1.push('x');
        assert_eq!(validate(&s).unwrap_err().code, "input-limit");
        s.files[0].1.clear();
        s.files[0].2 = " ".repeat(inputs::MAX_INPUT as usize + 1);
        assert_eq!(validate(&s).unwrap_err().code, "input-limit");
        let mut s = sample();
        s.manifest.push_str(&" ".repeat(inputs::MAX_INPUT as usize));
        assert_eq!(validate(&s).unwrap_err().code, "input-limit");
        let mut s = sample();
        for i in 0..3 {
            s.files.push((
                format!("z{i}.js"),
                "\0".repeat(inputs::MAX_INPUT as usize),
                "{}".into(),
            ));
        }
        assert_eq!(validate(&s).unwrap_err().code, "input-limit");
    }

    #[test]
    fn refuse_unpaired_or_unsupported_files_even_if_unexported() -> Result<()> {
        let dir = fixture()?;
        let root = dir.path();
        fs::create_dir(root.join("lib"))?;
        for file in [
            "lib/package.json",
            "lib/unused.mjs",
            "lib/orphan.js.contract.json",
            "lib/side.cjs",
            "lib/side.node",
            "lib/side.wasm",
            "lib/side.ts",
            "lib/side.mts",
            "lib/side.cts",
            "lib/side.jsx",
            "lib/side.JS",
            "lib/data.contract.json",
            "lib/bad file.js",
            "binding.gyp",
        ] {
            let path = root.join(file);
            fs::write(&path, "{}")?;
            assert!(discover(root).is_err(), "{file}");
            fs::remove_file(path)?;
        }
        fs::write(root.join("index.js"), [0xff_u8])?;
        assert_eq!(discover(root).unwrap_err().code, "invalid-utf8");
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn refuse_symlinks_and_unknown_executables() -> Result<()> {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let dir = fixture()?;
        let root = dir.path();
        let outside = tempfile::tempdir()?;
        symlink(root, outside.path().join("alias"))?;
        assert!(discover(&outside.path().join("alias/")).is_err());
        symlink(outside.path(), root.join("nested"))?;
        assert!(discover(root).is_err());
        fs::remove_file(root.join("nested"))?;
        symlink(root.join("index.js"), root.join("README.md"))?;
        assert!(discover(root).is_err());
        fs::remove_file(root.join("README.md"))?;
        fs::write(root.join("tool"), "#!/bin/sh")?;
        fs::set_permissions(root.join("tool"), fs::Permissions::from_mode(0o755))?;
        assert!(discover(root).is_err());
        Ok(())
    }
}
