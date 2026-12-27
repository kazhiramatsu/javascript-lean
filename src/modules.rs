//! A closed synchronous ES module graph. Only numeric indices from a
//! checked permutation enter Lean source. Names and source texts are data.
//! No JavaScript code or user-supplied Lean code is run by this profile.
use crate::{
    Error, HELP, Result, argument, inputs,
    lean::{self, Build},
    number,
    report::Report,
    sha256,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    time::{Duration, Instant},
};

#[cfg(test)]
#[path = "modules_tests.rs"]
mod tests;

pub const PROFILE: &str = "synchronous-modules-v1";
const SCHEMA: &str = "js-lean.module-bundle/1";
const AUDIT: &str = include_str!("../tests/Test262LiveAudit.lean");
const GOAL: &str = "ClosedGraph.checked";

macro_rules! model {
    ($($module:ident),+ $(,)?) => {
        &[$((stringify!($module), include_str!(concat!("../lean/", stringify!($module), ".lean")))),+]
    };
}
const MODEL: &[(&str, &str)] = model![
    TestNegativeGrammar,
    TestNegativeLex,
    TestNegativeHeader,
    Syntax,
    TextValue,
    Test262RuntimeLex,
    Test262RuntimeSyntax,
    Test262RuntimeParse,
    Test262RuntimeEnv,
    Test262RuntimeDynamic,
    Test262RuntimeStep,
    Test262Runtime,
    Test262ModuleSyntax,
    Test262ModuleRead,
    Test262ModuleSource,
    Test262ModuleResolve,
    Test262ModuleLoad,
    Test262ModuleLink,
    NumberValue,
    ValueLogic,
    ValueInput,
    ValueDomain,
    Test262Assert,
    Test262LiveSyntax,
    NumberPrecision,
    NumberOrder,
    Test262DecimalGrid,
    Test262DecimalRound,
    Test262Decimal,
    Test262LiveTerms,
    Test262LiveDefinitions,
    Test262LiveImports,
    Test262LiveRead,
    Test262LiveEnv,
    Test262LiveEval,
    Test262LiveSchedule,
    ObjectModel,
    ObjectAssignPlan,
    Test262LiveRun,
    Test262LiveLaws,
    Test262LiveProbe,
    Test262LiveReport,
    Test262Reflexivity,
];

const PRELUDE: &str = r#"import Test262LiveReport
import Test262Reflexivity
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262
namespace ClosedGraph
def files : List Modules.File := [
FILES]
"#;

// This untrusted computation only proposes the order and assertion count.
// A forged proposal cannot discharge either premise of ModuleLive.claim.
const INSPECT: &str = r#"
#eval do
  let proposed := if ModuleLive.check files then ModuleLive.details files else none
  IO.println (Lean.toJson proposed).compress
end ClosedGraph
"#;

const PROVE: &str = r#"
theorem checked : ModuleLive.Claim files ([ORDER], COUNT) :=
  ModuleLive.claim (by kernel_rfl) (by kernel_rfl)
end ClosedGraph
#print axioms ClosedGraph.checked
#eval do
  let data := ClosedGraph.files.toArray.map fun (f : Modules.File) => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
"#;

fn model_id() -> String {
    let mut parts = MODEL
        .iter()
        .copied()
        .chain([
            ("toolchain", lean::TOOLCHAIN),
            ("audit", AUDIT),
            ("prelude", PRELUDE),
            ("prove", PROVE),
        ])
        .map(|(name, text)| format!("{name}={}", sha256(text)))
        .collect::<Vec<_>>();
    parts.push(PROFILE.into());
    sha256(&parts.join("\n"))
}

#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    name: String,
    source: String,
    sha256: String,
}

fn basename(name: &str) -> Result<&str> {
    if inputs::valid_module(name)
        && name
            .as_bytes()
            .first()
            .is_some_and(|c| c.is_ascii_alphabetic() || b"_$".contains(c))
    {
        Ok(name)
    } else {
        Err(Error::new(
            "invalid-module",
            "expected a simple, case-sensitive .js or .mjs module name",
        ))
    }
}

fn load(paths: &[String]) -> Result<Vec<File>> {
    let mut root = None;
    let mut files = Vec::new();
    for arg in paths {
        if arg.starts_with("--") {
            return Err(Error::new("usage", HELP));
        }
        let path = Path::new(arg);
        let name = basename(
            path.file_name()
                .and_then(|x| x.to_str())
                .unwrap_or_default(),
        )?;
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .canonicalize()?;
        if root.get_or_insert_with(|| parent.clone()) != &parent {
            return Err(Error::new(
                "invalid-graph",
                "modules must share one directory",
            ));
        }
        let source = inputs::read(path)?;
        files.push(File {
            name: format!("./{name}"),
            sha256: sha256(&source),
            source,
        });
    }
    if files.is_empty() {
        return Err(Error::new("usage", HELP));
    }
    files[1..].sort_by(|a, b| a.name.cmp(&b.name));
    validate(&files)?;
    Ok(files)
}

fn validate(files: &[File]) -> Result<()> {
    if files.is_empty() || !files[1..].is_sorted_by(|a, b| a.name < b.name) {
        return Err(Error::new(
            "invalid-graph",
            "missing entry or unordered dependencies",
        ));
    }
    let mut ids = BTreeSet::new();
    for file in files {
        basename(file.name.strip_prefix("./").unwrap_or_default())?;
        if !ids.insert(&file.name) {
            return Err(Error::new("invalid-graph", "duplicate module"));
        }
        if file.source.len() as u64 > inputs::MAX_INPUT || file.sha256 != sha256(&file.source) {
            return Err(Error::new(
                "invalid-graph",
                "invalid module length or digest",
            ));
        }
    }
    if serde_json::to_vec(files)?.len() as u64 > inputs::MAX_CERT {
        return Err(Error::new(
            "input-limit",
            "module graph exceeds the certificate limit",
        ));
    }
    Ok(())
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Evidence {
    evaluation_order: Vec<String>,
    assertions: usize,
}

impl Evidence {
    fn positions(&self, files: &[File]) -> Result<String> {
        let names = files
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<std::collections::BTreeMap<_, _>>();
        let order = &self.evaluation_order;
        if names.len() != files.len()
            || order.len() != files.len()
            || order.iter().collect::<BTreeSet<_>>().len() != files.len()
            || order.last() != files.first().map(|f| &f.name)
        {
            return Err(Error::new(
                "invalid-graph",
                "expected a complete evaluation order ending at the entry",
            ));
        }
        let mut positions = Vec::new();
        for name in order {
            let index = names
                .get(name.as_str())
                .ok_or_else(|| Error::new("invalid-graph", "unknown module in order"))?;
            positions.push(format!("include_str \"m{index}.name\""));
        }
        Ok(positions.join(", "))
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Bundle {
    schema: String,
    profile: String,
    model_sha256: String,
    files: Vec<File>,
    evidence: Evidence,
}

impl Bundle {
    fn new(files: Vec<File>, evidence: Evidence) -> Self {
        Self {
            schema: SCHEMA.into(),
            profile: PROFILE.into(),
            model_sha256: model_id(),
            files,
            evidence,
        }
    }

    fn encoded(&self) -> Result<String> {
        let cert = serde_json::to_string_pretty(self)? + "\n";
        if cert.len() as u64 > inputs::MAX_CERT {
            return Err(Error::new(
                "input-limit",
                "graph certificate exceeds one MiB",
            ));
        }
        Ok(cert)
    }

    fn read(dir: &Path, sources: Option<&[String]>) -> Result<Self> {
        if !dir.symlink_metadata()?.is_dir() || fs::read_dir(dir)?.count() != 1 {
            return Err(Error::new("invalid-bundle", "expected only graph.json"));
        }
        let text = inputs::read_limited(&dir.join("graph.json"), inputs::MAX_CERT)?;
        let bundle: Self = serde_json::from_str(&text)?;
        if bundle.schema != SCHEMA
            || bundle.profile != PROFILE
            || bundle.model_sha256 != model_id()
            || text != bundle.encoded()?
        {
            return Err(Error::new(
                "invalid-bundle",
                "unexpected module profile, model or encoding",
            ));
        }
        validate(&bundle.files)?;
        bundle.evidence.positions(&bundle.files)?;
        if let Some(paths) = sources
            && bundle.files != load(paths)?
        {
            return Err(Error::new(
                "input-mismatch",
                "module names or contents differ from the bundle",
            ));
        }
        Ok(bundle)
    }
}

fn build(timeout: Duration) -> Result<Build> {
    let gates = AUDIT
        .lines()
        .filter_map(|line| line.strip_prefix("#print axioms "))
        .collect::<Vec<_>>();
    if !gates.contains(&"JsProof.Test262.ModuleLive.claim")
        || !gates.contains(&"JsProof.Test262.ModuleLive.Claim.executed")
    {
        return Err(Error::new("audit", "missing module soundness gates"));
    }
    Build::for_modules(timeout, MODEL, AUDIT, &gates)
}

fn prepare(dir: &Path, files: &[File]) -> Result<String> {
    fs::write(dir.join("lean-toolchain"), lean::TOOLCHAIN)?;
    let mut entries = Vec::new();
    for (i, file) in files.iter().enumerate() {
        fs::write(dir.join(format!("m{i}.name")), &file.name)?;
        fs::write(dir.join(format!("m{i}.raw")), &file.source)?;
        entries.push(format!(
            "  ⟨include_str \"m{i}.name\", include_str \"m{i}.raw\"⟩"
        ));
    }
    Ok(PRELUDE.replace("FILES", &entries.join(",\n")))
}

fn propose(build: &Build, files: Vec<File>) -> Result<Bundle> {
    let dir = tempfile::tempdir()?;
    let prelude = prepare(dir.path(), &files)?;
    fs::write(dir.path().join("Inspect.lean"), prelude + INSPECT)?;
    let json = build.lean(dir.path(), "module inspection", &["./Inspect.lean"])?;
    let proposal: Option<(Vec<String>, usize)> = serde_json::from_str(&json)?;
    let Some((evaluation_order, assertions)) = proposal else {
        return Err(Error::new(
            "not-proved",
            "no successful closed execution in the synchronous module fragment",
        ));
    };
    Ok(Bundle::new(
        files,
        Evidence {
            evaluation_order,
            assertions,
        },
    ))
}

fn prove(build: &Build, bundle: &Bundle) -> Result<lean::Audit> {
    let positions = bundle.evidence.positions(&bundle.files)?;
    let dir = tempfile::tempdir()?;
    let prelude = prepare(dir.path(), &bundle.files)?;
    let body = PROVE
        .replace("ORDER", &positions)
        .replace("COUNT", &bundle.evidence.assertions.to_string());
    fs::write(dir.path().join("Check.lean"), prelude + &body)?;
    let result = build.lean(dir.path(), "module proof", &["./Check.lean"])?;
    let (audit, echo) = result
        .split_once("\nsource ")
        .ok_or_else(|| Error::new("audit", "missing module sources"))?;
    let bytes: Vec<(String, String)> = serde_json::from_str(echo)?;
    if bytes.len() != bundle.files.len()
        || bytes
            .iter()
            .zip(&bundle.files)
            .any(|((name, source), f)| *name != f.name || *source != f.source)
    {
        return Err(Error::new(
            "input-mismatch",
            "Lean checked different module files",
        ));
    }
    lean::audit(audit, &[GOAL])
}

fn verified(build: &Build, bundle: &Bundle, command: &str, to: Option<&Path>) -> Result<Report> {
    let start = Instant::now();
    let proof = prove(build, bundle)?;
    let cert = bundle.encoded()?;
    let hash = sha256(&cert);
    if let Some(dir) = to {
        fs::create_dir(dir)?;
        fs::write(dir.join("graph.json"), cert)?;
    }
    let inputs = bundle
        .files
        .iter()
        .map(|file| {
            json!({
                "name":file.name,"sha256":file.sha256,"bytes":file.source.len()
            })
        })
        .collect::<Vec<_>>();
    let data = json!({
        "schema":"js-lean.module-report/1","profile":PROFILE,"ok":true,
        "mode":"strict-module","status":"proved","command":command,
        "scope":"closed synchronous evaluation with Test262 assertions",
        "entry":bundle.files[0].name,"inputs":inputs,
        "evaluationOrder":bundle.evidence.evaluation_order,"assertions":bundle.evidence.assertions,
        "modelSha256":bundle.model_sha256,"certificateSha256":hash,
        "proofAudit":proof,"modelAudit":build.gates,
        "run":{"threads":1,"lean":build.version,"coldMs":build.cold_ms,"proofMs":start.elapsed().as_millis()},
    });
    Ok(Report {
        json: data,
        code: 0,
    })
}

pub fn dispatch(command: &str, mut args: Vec<String>) -> Result<Report> {
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    match command {
        "verify" => {
            let path = argument(&mut args, "--bundle")?;
            let files = load(&args)?;
            let build = build(timeout)?;
            let bundle = propose(&build, files)?;
            verified(&build, &bundle, command, path.as_deref().map(Path::new))
        }
        "replay" => {
            let (dir, overrides) = match args.as_slice() {
                [dir] => (dir, None),
                [dir, flag, paths @ ..] if flag == "--source" && !paths.is_empty() => {
                    (dir, Some(paths))
                }
                _ => return Err(Error::new("usage", HELP)),
            };
            if dir.starts_with("--") {
                return Err(Error::new("usage", HELP));
            }
            let bundle = Bundle::read(Path::new(dir), overrides)?;
            verified(&build(timeout)?, &bundle, command, None)
        }
        _ => Err(Error::new("usage", HELP)),
    }
}
