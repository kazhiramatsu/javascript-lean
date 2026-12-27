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

const NAMESPACE_MODEL: &[(&str, &str)] = model![
    Test262ModuleEffects,
    Test262ModuleNamespaceInternal,
    Test262ModuleNamespaceLaws,
    Test262ModuleNamespaceKeys,
    Test262ModuleNamespaceSyntax,
    Test262ModuleNamespaceWorld,
    Test262ModuleNamespaceIntegrity,
    Test262ModuleNamespaceLoop,
    Test262ModuleNamespaceSuper,
    Test262ModuleNamespaceEval,
    Test262ModuleNamespaceScan,
    Test262ModuleNamespaceTerms,
    Test262ModuleNamespaceExpression,
    Test262ModuleNamespaceClass,
    Test262ModuleNamespaceArrays,
    Test262ModuleNamespaceForOf,
    Test262ModuleNamespaceRead,
    Test262ModuleNamespacePass,
    Test262ModuleNamespaceReport,
];
const NAMESPACE_AUDIT: &str = concat!(
    "import Test262ModuleNamespaceLaws\n",
    include_str!("../tests/Test262ModuleNamespaceReportAudit.lean"),
    "\n#print axioms JsProof.Test262.ModuleNamespace.Parse.full_source\n",
    "#print axioms JsProof.Test262.ModuleNamespace.sound\n",
    "#print axioms JsProof.Test262.ModuleEffects.Evaluated.unique\n",
    "#print axioms JsProof.Test262.ModuleNamespace.descriptor_and_assignment\n",
    "#print axioms JsProof.Test262.ModuleNamespace.no_prototype\n",
    "#print axioms JsProof.Test262.ModuleNamespace.own_keys\n",
    "#print axioms JsProof.Test262.ModuleNamespace.repeat_failure\n",
    "#print axioms JsProof.Test262.ModuleNamespace.via_accessor\n",
);

const META_MODEL: &[(&str, &str)] = model![
    TestNegativeImportGrammar,
    TestNegativeNames,
    TestNegativeImportLex,
    TestNegativeImportRead,
    TestNegativeParameters,
    TestNegativeBindingRead,
    TestNegativeClassGrammar,
    TestNegativeClassRead,
    TestNegativeScopeGrammar,
    TestNegativeClasses,
    TestNegativeScopeRead,
    TestNegativeScopes,
    TestNegativeModuleGrammar,
    TestNegativeModuleLex,
    TestNegativeControlLex,
    TestNegativeControlGrammar,
    TestNegativeControlFlow,
    TestNegativeControlShape,
    TestNegativeControlScope,
    TestNegativeControlBasics,
    TestNegativeControl,
    ObjectDescriptor,
    ObjectKeys,
    ObjectProxyChecks,
    ObjectDefineOwn,
    ObjectIntegrityLevel,
    ObjectIntegrityCheck,
    ObjectAccess,
    ObjectRules,
    ObjectBounds,
    ObjectPrototypeWalk,
    ObjectPrototype,
    Test262ModuleMetaHeap,
    Test262ModuleMetaSyntax,
    Test262ModuleMetaTerms,
    Test262ModuleMetaScript,
    Test262ModuleMetaTests,
    Test262ModuleMetaRead,
    Test262ModuleMetaObjects,
    Test262ModuleMetaWorld,
    Test262ModuleMetaEval,
    Test262ModuleCheck,
    Test262ModuleMetaPass,
    Test262ModuleMetaReport,
];
const META_AUDIT: &str = concat!(
    include_str!("../tests/Test262ModuleMetaReportAudit.lean"),
    "\n#print axioms JsProof.Test262.ModuleMeta.Parse.full_source\n",
    "#print axioms JsProof.Test262.ModuleMeta.sound\n",
    "#print axioms JsProof.Test262.ModuleMeta.initial\n",
    "#print axioms JsProof.Test262.ModuleMeta.repeated\n",
    "#print axioms JsProof.Test262.ModuleMeta.frame\n",
    "#print axioms JsProof.Test262.ModuleMeta.allocated_distinct\n",
    "#print axioms JsProof.Test262.ModuleMeta.imported_context\n",
    "#print axioms JsProof.Test262.ModuleMeta.imported_value\n",
    "#print axioms JsProof.Test262.ModuleMeta.edit_retains_identity\n",
    "#print axioms JsProof.Test262.ModuleMeta.frozen\n",
    "#print axioms JsProof.Test262.ModuleMeta.eval_error\n",
);

// JSON graphs share the scheduler with the base profile. Keep the
// asynchronous jobs and the general namespace evaluator out of this build.
const JSON_MODEL: &[(&str, &str)] = model![
    Test262ObjectBoxLex,
    Test262ObjectValues,
    Test262ModuleNamespaceInternal,
    Test262ModuleNamespaceKeys,
    Test262RealmNames,
    Test262ModuleJSONLex,
    Test262DecimalEquiv,
    Test262NumberTextGrid,
    Test262NumericText,
    Test262NumberText,
    Test262ModuleJSONData,
    Test262ModuleJSONSyntax,
    Test262ModuleJSONRead,
    Test262ModuleJSONGraph,
    ObjectAccess,
    ObjectRules,
    Test262PropertyHelper,
    Test262CopyHelper,
    Test262ModuleJSONWorld,
    Test262Number,
    Test262ObjectBoxNumbers,
    Test262ModuleJSONEffects,
    Test262ModuleJSONExecution,
    Test262ModuleJSONCliReport,
];
const JSON_AUDIT: &str = concat!(
    include_str!("../tests/Test262ModuleJSONCliReportAudit.lean"),
    "\n#print axioms JsProof.Test262.ModuleJSON.Data.consumed\n",
    "#print axioms JsProof.Test262.ModuleJSON.Data.proto_is_data\n",
    "#print axioms JsProof.Test262.ModuleJSON.parsed_json\n",
    "#print axioms JsProof.Test262.ModuleJSON.arranged\n",
    "#print axioms JsProof.Test262.ModuleJSON.read_sound\n",
    "#print axioms JsProof.Test262.ModuleJSON.cache_hit\n",
    "#print axioms JsProof.Test262.ModuleJSON.identity\n",
    "#print axioms JsProof.Test262.ModuleJSON.shared\n",
    "#print axioms JsProof.Test262.ModuleJSON.field_get\n",
    "#print axioms JsProof.Test262.ModuleJSON.installed\n",
    "#print axioms JsProof.Test262.ModuleJSON.published\n",
    "#print axioms JsProof.Test262.ModuleJSON.run_iff\n",
    "#print axioms JsProof.Test262.ModuleJSON.imports_iff\n",
);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum Profile {
    #[serde(rename = "synchronous-modules-v1")]
    Live,
    #[serde(rename = "namespace-modules-v1")]
    Namespace,
    #[serde(rename = "import-meta-modules-v1")]
    Meta,
    #[serde(rename = "json-modules-v1")]
    Json,
}

struct Extension {
    parent: Profile,
    namespace: &'static str,
    profile: &'static str,
    modules: &'static [(&'static str, &'static str)],
    audit: &'static str,
}

impl Profile {
    fn extension(self) -> Option<Extension> {
        match self {
            Self::Live => None,
            Self::Namespace => Some(Extension {
                parent: Self::Live,
                namespace: "ModuleNamespace",
                profile: "namespace-modules-v1",
                modules: NAMESPACE_MODEL,
                audit: NAMESPACE_AUDIT,
            }),
            Self::Json => Some(Extension {
                parent: Self::Live,
                namespace: "ModuleJSONCli",
                profile: "json-modules-v1",
                modules: JSON_MODEL,
                audit: JSON_AUDIT,
            }),
            Self::Meta => Some(Extension {
                parent: Self::Namespace,
                namespace: "ModuleMeta",
                profile: "import-meta-modules-v1",
                modules: META_MODEL,
                audit: META_AUDIT,
            }),
        }
    }

    // Only transform fixed templates. Names and sources are separate files.
    fn template(self, text: &str) -> String {
        let Some(ext) = self.extension() else {
            return text.to_owned();
        };
        text.replace(
            "Test262LiveReport",
            &format!("Test262{}Report", ext.namespace),
        )
        .replace("ModuleLive", ext.namespace)
    }

    fn model_id(self) -> String {
        let Some(ext) = self.extension() else {
            return model_id();
        };
        let mut parts = vec![
            format!("parent={}", ext.parent.model_id()),
            ext.profile.into(),
        ];
        for (name, source) in ext.modules {
            parts.push(format!("{name}={}", sha256(source)));
        }
        parts.push(format!("audit={}", sha256(ext.audit)));
        parts.push(format!("prelude={}", sha256(&self.template(PRELUDE))));
        parts.push(format!("prove={}", sha256(&self.template(PROVE))));
        sha256(&parts.join("\n"))
    }

    fn enable(self, build: &mut Build) -> Result<()> {
        if let Some(ext) = self.extension() {
            let claim = format!("JsProof.Test262.{}.claim", ext.namespace);
            let executed = format!("JsProof.Test262.{}.Claim.executed", ext.namespace);
            if !build.gates.contains_key(&claim) {
                ext.parent.enable(build)?;
                let gates = module_gates(ext.audit, &claim, &executed)?;
                build.add_modules(ext.modules, ext.audit, &gates)?;
            }
        }
        Ok(())
    }
}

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
    if (inputs::valid_module(name) || inputs::valid_json_module(name))
        && name
            .as_bytes()
            .first()
            .is_some_and(|c| c.is_ascii_alphabetic() || b"_$".contains(c))
    {
        Ok(name)
    } else {
        Err(Error::new(
            "invalid-module",
            "expected a simple, case-sensitive .js, .mjs or .json module name",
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

fn has_json(files: &[File]) -> bool {
    files.iter().any(|f| f.name.ends_with(".json"))
}

fn validate(files: &[File]) -> Result<()> {
    if files.is_empty() || !files[1..].is_sorted_by(|a, b| a.name < b.name) {
        return Err(Error::new(
            "invalid-graph",
            "missing entry or unordered dependencies",
        ));
    }
    if files[0].name.ends_with(".json") {
        return Err(Error::new("invalid-graph", "expected a .js or .mjs entry"));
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
    profile: Profile,
    model_sha256: String,
    files: Vec<File>,
    evidence: Evidence,
}

impl Bundle {
    fn new(profile: Profile, files: Vec<File>, evidence: Evidence) -> Self {
        Self {
            schema: SCHEMA.into(),
            profile,
            model_sha256: profile.model_id(),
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
            || (bundle.profile == Profile::Json) != has_json(&bundle.files)
            || bundle.model_sha256 != bundle.profile.model_id()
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

fn module_gates(source: &'static str, claim: &str, executed: &str) -> Result<Vec<&'static str>> {
    let gates = source
        .lines()
        .filter_map(|line| line.strip_prefix("#print axioms "))
        .collect::<Vec<_>>();
    if !gates.contains(&claim) || !gates.contains(&executed) {
        return Err(Error::new("audit", "missing module soundness gates"));
    }
    Ok(gates)
}

fn build(timeout: Duration) -> Result<Build> {
    let gates = module_gates(
        AUDIT,
        "JsProof.Test262.ModuleLive.claim",
        "JsProof.Test262.ModuleLive.Claim.executed",
    )?;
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

// This cheap prefilter avoids loading an extra model on rejected graphs.
// Candidate comments and strings may still trigger inspection. Both
// entry points of the supported grammar require a literal word token.
fn may_use_metadata(source: &str) -> bool {
    source
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '$' && c != '_')
        .any(|word| matches!(word, "meta" | "eval"))
}

fn propose(build: &mut Build, files: Vec<File>) -> Result<Bundle> {
    let dir = tempfile::tempdir()?;
    let script = prepare(dir.path(), &files)? + INSPECT;
    let profiles: &[Profile] = if has_json(&files) {
        &[Profile::Json]
    } else {
        &[Profile::Live, Profile::Namespace, Profile::Meta]
    };
    for &profile in profiles {
        // With neither token the metadata fragment has no relevant
        // operation. Only Lean can accept a candidate execution.
        if profile == Profile::Meta && !files.iter().any(|f| may_use_metadata(&f.source)) {
            continue;
        }
        profile.enable(build)?;
        fs::write(dir.path().join("Inspect.lean"), profile.template(&script))?;
        let json = build.lean(dir.path(), "module inspection", &["./Inspect.lean"])?;
        let proposal: Option<(Vec<String>, usize)> = serde_json::from_str(&json)?;
        if let Some((evaluation_order, assertions)) = proposal {
            return Ok(Bundle::new(
                profile,
                files,
                Evidence {
                    evaluation_order,
                    assertions,
                },
            ));
        }
    }
    Err(Error::new(
        "not-proved",
        "no successful closed execution in the synchronous module fragments",
    ))
}

fn prove(build: &Build, bundle: &Bundle) -> Result<lean::Audit> {
    let positions = bundle.evidence.positions(&bundle.files)?;
    let dir = tempfile::tempdir()?;
    let prelude = prepare(dir.path(), &bundle.files)?;
    let body = PROVE
        .replace("ORDER", &positions)
        .replace("COUNT", &bundle.evidence.assertions.to_string());
    fs::write(
        dir.path().join("Check.lean"),
        bundle.profile.template(&(prelude + &body)),
    )?;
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
        "schema":"js-lean.module-report/1","profile":bundle.profile,"ok":true,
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
            let mut build = build(timeout)?;
            let bundle = propose(&mut build, files)?;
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
            let mut build = build(timeout)?;
            bundle.profile.enable(&mut build)?;
            verified(&build, &bundle, command, None)
        }
        _ => Err(Error::new("usage", HELP)),
    }
}
