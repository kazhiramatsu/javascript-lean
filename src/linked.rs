//! Contracts on a closed graph of synchronous functions. A search result
//! only selects the proof to replay. Neither input text nor evidence is
//! interpolated into Lean, and no JavaScript is executed.
use crate::{
    Error, HELP, MAX_BUDGET, Report, Result, Snapshot, argument, inputs,
    lean::{self, Build},
    number, sha256,
    whole_file::{Module, embedded},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::{Duration, Instant},
};

#[path = "distribution.rs"]
mod distribution;
#[path = "emission.rs"]
mod emission;
pub(crate) use distribution::Format;

#[cfg(test)]
#[path = "distribution_tests.rs"]
mod distribution_tests;

#[cfg(test)]
#[path = "linked_tests.rs"]
mod tests;

pub const PROFILE: &str = "linked-bigint-v1";
const SCHEMA: &str = "js-lean.linked-bundle/1";
const SCOPE: &str = "Only calls to exported entry functions with the declared arity and argument kinds. Direct third-party calls to dependency exports are outside this guarantee.";
const MAP_SCOPE: &str = "The only entry receives one ordinary dense array with the declared primitive element kind. Array.prototype.map and default species are intact. The callback cannot access its extra arguments. The bound applies separately to each element. Direct third-party calls to dependency exports are outside this guarantee.";
const MODEL: &[Module] = embedded!(
    Inspect,
    LinkedAliases,
    LinkedMap,
    LinkedMapLaws,
    LinkedSource,
    LinkedGraph,
    LinkedLaws,
    LinkedBoundary,
    LinkedSearch,
    LinkedLocation
);
const AUDIT: &str = include_str!("../lean/LinkedAudit.lean");
const INSPECT: &str = include_str!("../lean/LinkedInspect.lean");
const REPLAY: &str = include_str!("../lean/LinkedReplay.lean");
const GATES: &[&str] = &[
    "JsProof.Linked.Location.history",
    "JsProof.Linked.Location.observed",
    "JsProof.Linked.Location.scanned",
    "JsProof.Linked.Location.observed_trace",
    "JsProof.Linked.Location.Reported.trace",
    "JsProof.Linked.Location.Trace.each",
    "JsProof.Linked.Location.Entered.opened",
    "JsProof.Linked.Location.Entered.body",
    "JsProof.Linked.Location.observed_frames",
    "JsProof.Linked.claims_iff",
    "JsProof.Linked.external",
    "JsProof.Linked.counterexample",
    "JsProof.Linked.unique",
    "JsProof.Linked.Alias.preserves",
    "JsProof.Linked.DenseMap.project",
    "JsProof.Linked.DenseMap.dispatch",
    "JsProof.Linked.DenseMap.deterministic",
    "JsProof.Linked.DenseMap.exactCount",
    "JsProof.Linked.DenseMap.point_iff",
    "JsProof.Linked.DenseMap.covered",
    "JsProof.Linked.source_iff",
    "JsProof.Linked.mapBoundary",
    "JsProof.Linked.badElement",
    "JsProof.Linked.badResult",
];
const GOALS: &[&str] = &[
    "CheckedLinked.binding",
    "CheckedLinked.result",
    "CheckedLinked.boundary",
    "CheckedLinked.callback",
    "CheckedLinked.mapped",
    "CheckedLinked.singleton",
    "CheckedLinked.mismatch",
];

fn model_id() -> String {
    let mut parts = vec![PROFILE.to_owned(), format!("base={}", lean::model_id())];
    for (name, source) in MODEL.iter().copied().chain([
        ("LinkedAudit", AUDIT),
        ("LinkedInspect", INSPECT),
        ("LinkedReplay", REPLAY),
    ]) {
        parts.push(format!("{name}={}", sha256(source)));
    }
    sha256(&parts.join("\n"))
}

fn build(timeout: Duration) -> Result<Build> {
    let mut build = Build::new(timeout)?;
    build.add_modules(MODEL, AUDIT, GATES)?;
    Ok(build)
}

// The first pair is the entry. Preserve every pair in CLI order, including
// for --source comparisons. The graph never contains a filesystem path.
type File = (String, String, String);
type Graph = Vec<File>;

fn load(paths: &[String]) -> Result<Graph> {
    let (pairs, rest) = paths.as_chunks::<2>();
    if pairs.is_empty() || !rest.is_empty() || paths.iter().any(|s| s.starts_with("--")) {
        return Err(Error::new("usage", HELP));
    }
    let mut root = None;
    let mut graph = Vec::new();
    let mut bytes = 0;
    for pair in pairs {
        for path in pair {
            let parent = Path::new(path)
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            if !parent.symlink_metadata()?.is_dir() {
                return Err(Error::new(
                    "unsafe-path",
                    "expected a non-symlink directory",
                ));
            }
            let parent = parent.canonicalize()?;
            if root.get_or_insert_with(|| parent.clone()) != &parent {
                return Err(Error::new(
                    "invalid-graph",
                    "modules and contracts must share a directory",
                ));
            }
        }
        let file = Snapshot::load(pair[0].as_ref(), pair[1].as_ref())?;
        bytes += file.module.len() + file.source.len() + file.spec.len();
        if bytes as u64 > inputs::MAX_CERT {
            return Err(Error::new("input-limit", "linked graph exceeds one MiB"));
        }
        graph.push((file.module, file.source, file.spec));
    }
    graph_json(&graph)?;
    Ok(graph)
}

fn graph_json(graph: &[File]) -> Result<String> {
    let mut names = BTreeSet::new();
    if graph.is_empty()
        || graph.iter().any(|(file, source, spec)| {
            !inputs::valid_module(file)
                || !names.insert(file)
                || source.len() as u64 > inputs::MAX_INPUT
                || spec.len() as u64 > inputs::MAX_INPUT
        })
    {
        return Err(Error::new(
            "invalid-graph",
            "empty graph, duplicate or invalid module, or oversized input",
        ));
    }
    let raw = serde_json::to_string(graph)?;
    if raw.len() as u64 > inputs::MAX_CERT {
        return Err(Error::new("input-limit", "linked graph exceeds one MiB"));
    }
    Ok(raw)
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Violation {
    function: String,
    args: Vec<Value>,
    bound: u32,
    target: String,
    actual: Vec<Value>,
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Evidence {
    Tickets(Vec<Value>),
    Violation(Violation),
}

impl Evidence {
    fn check_bounds(&self, budget: u32) -> Result<()> {
        let valid = match self {
            Self::Tickets(ts) => {
                !ts.is_empty()
                    && ts.iter().all(|t| {
                        t["bound"].as_u64().is_some_and(|n| n <= u64::from(budget))
                            && matches!(t["verdict"].as_str(), Some("proved" | "refuted"))
                            && t["sample"].is_array()
                            && t.get("actual")
                                .is_some_and(|v| v.is_null() == (t["verdict"] == "proved"))
                    })
            }
            Self::Violation(v) => v.bound <= budget,
        };
        if !valid || budget > MAX_BUDGET {
            return Err(Error::new(
                "invalid-proof",
                "invalid linked evidence or step budget",
            ));
        }
        Ok(())
    }

    fn all_proved(&self) -> bool {
        matches!(self, Self::Tickets(ts) if !ts.is_empty() && ts.iter().all(|t| t["verdict"] == "proved"))
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Bundle {
    schema: String,
    profile: String,
    toolchain: String,
    model_sha256: String,
    graph_sha256: String,
    evidence_sha256: String,
    graph: Graph,
    #[serde(skip_serializing_if = "Option::is_none")]
    manifest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    emitted: Option<emission::Output>,
    budget: u32,
    evidence: Evidence,
}

impl Bundle {
    fn create(
        format: Format,
        graph: Graph,
        manifest: Option<String>,
        budget: u32,
        evidence: Evidence,
    ) -> Result<Self> {
        evidence.check_bounds(budget)?;
        let (raw, _) = format.encode(&graph, manifest.as_deref())?;
        Ok(Self {
            schema: format.schema().into(),
            profile: format.profile().into(),
            toolchain: lean::TOOLCHAIN.trim().into(),
            model_sha256: format.model_id(),
            graph_sha256: sha256(&raw),
            evidence_sha256: sha256(&serde_json::to_string(&evidence)?),
            graph,
            manifest,
            emitted: None,
            budget,
            evidence,
        })
    }

    fn encoded(&self) -> Result<String> {
        let text = serde_json::to_string_pretty(self)? + "\n";
        if text.len() as u64 > inputs::MAX_CERT {
            return Err(Error::new(
                "input-limit",
                "linked certificate exceeds one MiB",
            ));
        }
        Ok(text)
    }

    fn read_as(format: Format, dir: &Path, paths: Option<&[String]>) -> Result<Self> {
        if !dir.symlink_metadata()?.is_dir() || fs::read_dir(dir)?.count() != 1 {
            return Err(Error::new(
                "invalid-bundle",
                format!("expected only {}", format.bundle_name()),
            ));
        }
        let raw = inputs::read_limited(&dir.join(format.bundle_name()), inputs::MAX_CERT)?;
        let given: Self = serde_json::from_str(&raw)?;
        let mut checked = Self::create(
            format,
            given.graph,
            given.manifest,
            given.budget,
            given.evidence,
        )?;
        checked.attach(given.emitted)?;
        if raw != checked.encoded()? {
            return Err(Error::new(
                "invalid-bundle",
                "linked profile, model, digest or encoding mismatch",
            ));
        }
        if let Some(paths) = paths {
            let (graph, manifest) = format.load(paths)?;
            if checked.graph != graph || checked.manifest != manifest {
                return Err(Error::new(
                    "input-mismatch",
                    "module inventory, source, contract or manifest changed",
                ));
            }
        }
        Ok(checked)
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum Proposal {
    Evidence(Evidence),
    Error(Value),
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Function {
    name: String,
    offset: usize,
    exported: bool,
    params: Vec<String>,
    domain: Vec<Kind>,
    pre: Value,
    post: Value,
}

#[derive(Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Bigint,
    Boolean,
}

impl Function {
    // Lean also re-parses the exact integer digits and requires a canonical echo.
    fn accepts(&self, args: &[Value]) -> bool {
        self.domain.len() == args.len()
            && self.domain.iter().zip(args).all(|(kind, v)| match kind {
                Kind::Boolean => v.is_boolean(),
                Kind::Bigint => v.as_str().is_some_and(|s| s.ends_with('n')),
            })
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Import {
    module: String,
    local: String,
    target: String,
    offset: usize,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Alias {
    name: String,
    offset: usize,
    init: String,
    value_offset: usize,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Mapping {
    name: String,
    import_binding: String,
    aliases: Vec<Alias>,
    callback: String,
    parameter: String,
    target: String,
    receiver_offset: usize,
    callback_offset: usize,
    element_kind: Kind,
    element_post: Value,
}

impl Mapping {
    // Validate reported byte offsets and the initialized-name chain
    // independently of the proof of callback identity.
    fn references(&self, source: &str, mut after: usize) -> bool {
        let at = |offset: usize, name: &str| {
            !name.is_empty()
                && source
                    .get(offset..)
                    .and_then(|s| s.strip_prefix(name))
                    .is_some_and(|tail| {
                        !tail.starts_with(|c: char| {
                            c.is_ascii_alphanumeric() || c == '$' || c == '_'
                        })
                    })
        };
        let mut available = BTreeSet::from([self.import_binding.as_str()]);
        for a in &self.aliases {
            if !(after < a.offset
                && a.offset < a.value_offset
                && at(a.offset, &a.name)
                && at(a.value_offset, &a.init)
                && a.name != self.parameter
                && available.contains(a.init.as_str())
                && available.insert(&a.name))
            {
                return false;
            }
            after = a.value_offset;
        }
        after < self.receiver_offset
            && self.receiver_offset < self.callback_offset
            && at(self.receiver_offset, &self.parameter)
            && at(self.callback_offset, &self.callback)
            && available.contains(self.callback.as_str())
    }

    fn domain(&self) -> &'static str {
        match self.element_kind {
            Kind::Bigint => "bigint[]",
            Kind::Boolean => "boolean[]",
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Echo {
    input: String,
    evidence: Evidence,
    all_proved: bool,
    declarations: Vec<Function>,
    entry_points: Vec<String>,
    imports: Vec<Import>,
    mapping: Option<Mapping>,
    public_api: Option<Vec<distribution::Api>>,
    comparison: Option<emission::Comparison>,
    #[serde(default)]
    site: Value,
    #[serde(default)]
    expected: Value,
}

impl Echo {
    fn validate(&self, cert: &Bundle) -> Result<()> {
        let (raw, routes) = cert.input()?;
        let linked = cert.format()? == Format::Linked;
        if self.input != raw || self.evidence != cert.evidence {
            return Err(Error::new(
                "input-mismatch",
                "Lean checked different inputs or evidence",
            ));
        }
        let lengths = cert
            .graph
            .iter()
            .map(|(name, src, _)| (name.as_str(), src.len()))
            .collect::<BTreeMap<_, _>>();
        let mut functions = BTreeMap::new();
        let mut entries = Vec::new();
        for f in &self.declarations {
            let (file, local) = f.name.split_once("::").unwrap_or_default();
            if local.is_empty()
                || local.contains("::")
                || lengths.get(file).is_none_or(|len| f.offset >= *len)
                || f.params.len() != f.domain.len()
                || functions.insert(f.name.as_str(), f).is_some()
            {
                return Err(Error::new("audit", "invalid linked declaration inventory"));
            }
            if linked && file == cert.graph[0].0 && f.exported {
                if f.pre.as_bool() != Some(true) {
                    return Err(Error::new(
                        "open-precondition",
                        "an exported entry function requires a precondition",
                    ));
                }
                entries.push(f.name.clone());
            }
        }
        if !linked {
            self.validate_api(&routes, &functions)?;
        } else if self.public_api.is_some() || entries.is_empty() || entries != self.entry_points {
            return Err(Error::new("audit", "inconsistent external entry points"));
        }
        for import in &self.imports {
            if import.local.is_empty()
                || lengths
                    .get(import.module.as_str())
                    .is_none_or(|len| import.offset >= *len)
                || functions
                    .get(import.target.as_str())
                    .is_none_or(|f| !f.exported)
            {
                return Err(Error::new("audit", "invalid linked import"));
            }
        }
        let (file, source, spec) = &cert.graph[0];
        let contract: Value = serde_json::from_str(spec)?;
        if let Some(m) = &self.mapping {
            let point = &self.declarations[0];
            let valid = contract["schema"] == "js-lean.map-contract/1"
                && contract["args"][&m.parameter] == m.domain()
                && contract["post"]["map"] == m.element_post
                && self.entry_points.len() == 1
                && self.entry_points[0] == m.name
                && point.name == m.name
                && point.params.as_slice() == std::slice::from_ref(&m.parameter)
                && point.domain.as_slice() == std::slice::from_ref(&m.element_kind)
                && m.references(source, point.offset)
                && self.imports.iter().any(|edge| {
                    edge.module == *file
                        && edge.target == m.target
                        && edge.local == m.import_binding
                })
                && functions
                    .get(m.target.as_str())
                    .is_some_and(|f| f.domain == point.domain);
            if !valid {
                return Err(Error::new("audit", "invalid array callback binding"));
            }
        } else if contract["schema"] == "js-lean.map-contract/1" {
            return Err(Error::new("audit", "missing array callback binding"));
        }
        let matches = match &self.evidence {
            Evidence::Tickets(ts) => {
                ts.len() == self.declarations.len()
                    && ts.iter().zip(&self.declarations).all(|(ticket, f)| {
                        ticket["name"] == f.name
                            && ticket["offset"] == f.offset
                            && ticket["exported"] == f.exported
                            && ticket["sample"].as_array().is_some_and(|a| f.accepts(a))
                    })
            }
            Evidence::Violation(v) => {
                functions
                    .get(v.function.as_str())
                    .is_some_and(|f| f.accepts(&v.args))
                    && functions
                        .get(v.target.as_str())
                        .is_some_and(|f| f.accepts(&v.actual))
            }
        };
        if !matches || self.all_proved != self.evidence.all_proved() {
            return Err(Error::new(
                "audit",
                "linked declarations and verdict disagree",
            ));
        }
        Ok(())
    }
}

fn job(raw: &str, budget: u32) -> Result<tempfile::TempDir> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("lean-toolchain"), lean::TOOLCHAIN)?;
    fs::write(dir.path().join("graph.json"), raw)?;
    fs::write(dir.path().join("budget.txt"), budget.to_string())?;
    Ok(dir)
}

fn propose_for(
    build: &Build,
    format: Format,
    graph: Graph,
    manifest: Option<String>,
    budget: u32,
) -> Result<Bundle> {
    let (raw, _) = format.encode(&graph, manifest.as_deref())?;
    let dir = job(&raw, budget)?;
    fs::write(dir.path().join("LinkedInspect.lean"), format.inspect())?;
    let out = build.lean(dir.path(), "LinkedInspect", &["./LinkedInspect.lean"])?;
    match serde_json::from_str(&out)? {
        Proposal::Evidence(evidence) => Bundle::create(format, graph, manifest, budget, evidence),
        Proposal::Error(d) => Err(crate::diagnostics::proposal(&d, &graph)),
    }
}

// Replay in a fresh job. No search result, saved status, or graph-supplied
// module can replace the required checked statements and exact data echo.
fn checked(cert: &Bundle, out: &str) -> Result<(lean::Audit, Echo)> {
    let (lines, data) = out
        .split_once("\ndata ")
        .ok_or_else(|| Error::new("audit", "missing linked proof data"))?;
    let audit = lean::audit(lines, &cert.goals()?)?;
    let echo: Echo = serde_json::from_str(data)?;
    echo.validate(cert)?;
    echo.match_output(cert)?;
    Ok((audit, echo))
}

enum Mode<'a> {
    Verify(Option<&'a Path>),
    Replay { compare: bool },
}

fn verified(build: &Build, cert: &Bundle, mode: Mode<'_>) -> Result<Report> {
    let start = Instant::now();
    let text = cert.encoded()?;
    let format = cert.format()?;
    let (raw, _) = cert.input()?;
    let dir = job(&raw, cert.budget)?;
    fs::write(
        dir.path().join("evidence.json"),
        serde_json::to_vec(&cert.evidence)?,
    )?;
    if let Some(output) = &cert.emitted {
        fs::write(dir.path().join("emission.json"), output.raw()?)?;
    }
    fs::write(dir.path().join("LinkedReplay.lean"), cert.script()?)?;
    let out = build
        .lean(dir.path(), "LinkedReplay", &["./LinkedReplay.lean"])
        .map_err(|failure| {
            if failure.code == "tool-failure"
                && let Some(output) = &cert.emitted
                && let Ok(Some(detail)) = output.diagnose(build, dir.path(), &cert.graph)
            {
                return detail;
            }
            failure
        })?;
    let (proof, echo) = checked(cert, &out)?;
    let inputs = cert
        .graph
        .iter()
        .map(|(name, src, spec)| {
            json!({
                "module":name, "source":{"bytes":src.len(),"sha256":sha256(src)},
                "spec":{"bytes":spec.len(),"sha256":sha256(spec)}
            })
        })
        .collect::<Vec<_>>();
    let (mut claims, mut violation, from_entry) = match &echo.evidence {
        Evidence::Tickets(ts) => (ts.clone(), Value::Null, None),
        Evidence::Violation(v) => (
            vec![],
            json!(v),
            Some(echo.entry_points.contains(&v.function)),
        ),
    };
    let mut declarations = serde_json::to_value(&echo.declarations)?;
    // The proof works pointwise. The public report describes the actual
    // function and lifts any failing element to a singleton array.
    if let Some(m) = &echo.mapping {
        declarations[0]["domain"] = json!([m.domain()]);
        declarations[0]["post"] = json!({"map":m.element_post});
        if from_entry == Some(true) {
            violation["args"] = json!([violation["args"]]);
            violation["index"] = json!(0);
        }
        if let Some(point) = claims.first_mut() {
            point["sample"] = json!([point["sample"]]);
            if let Some(value) = point["actual"].get("return") {
                point["actual"] = json!({"return":[value]});
            }
        }
    }
    let code = u8::from(!echo.all_proved);
    let mut data = json!({
        "schema":format.report(),"profile":format.profile(),"mode":"strict-module",
        "command":if matches!(mode, Mode::Verify(_)) { "verify" } else { "replay" },
        "inputOrigin":if matches!(mode, Mode::Replay { compare:false }) { "snapshot" } else { "current" },
        "allProved":echo.all_proved, "violationFromEntry":from_entry,
        "status":if echo.all_proved {"proved"} else {"refuted"},"ok":echo.all_proved,
        "scope":format.scope(echo.mapping.is_some()), "mapping":echo.mapping,
        "entry":cert.graph[0].0, "entryPoints":echo.entry_points, "imports":echo.imports,
        "inputs":inputs, "declarations":declarations, "claims":claims, "violation":violation,
        "graphSha256":cert.graph_sha256, "evidenceSha256":cert.evidence_sha256,
        "modelSha256":cert.model_sha256, "certificateSha256":sha256(&text),
        "proofAudit":proof, "modelAudit":build.gates,
        "run":{"threads":1,"lean":build.version,"toolchain":cert.toolchain,"budget":cert.budget,
            "coldMs":build.cold_ms,"proofMs":start.elapsed().as_millis()},
    });
    if let Some(emitted) = echo.emission_report(cert) {
        data["emitted"] = emitted;
    }
    if let Some(api) = &echo.public_api {
        data["publicApi"] = json!(api);
        data["coverage"] = json!({
            "modules":cert.graph.len(),"functions":echo.declarations.len(),
            "publicNames":api.len(),"publicFunctions":echo.entry_points.len(),
            "resolvedImports":echo.imports.len(),
        });
    }
    if let Some(manifest) = &cert.manifest {
        if let Some(fields) = data.as_object_mut() {
            fields.remove("entry");
        }
        data["manifest"] = json!({"bytes":manifest.len(),"sha256":sha256(manifest)});
    }
    if !echo.all_proved {
        crate::diagnostics::graph(&mut data, &cert.graph, &echo.site, &echo.expected);
    }
    if let Mode::Verify(Some(path)) = mode {
        fs::create_dir(path)?;
        fs::write(path.join(format.bundle_name()), text)?;
    }
    Ok(Report { json: data, code })
}

pub fn dispatch(format: Format, command: &str, mut args: Vec<String>) -> Result<Report> {
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    let output = emission::Output::take(format, &mut args)?;
    match command {
        "verify" => {
            let path = argument(&mut args, "--bundle")?;
            let budget = number(&mut args, "--budget", 128, 0, MAX_BUDGET)?;
            let (graph, manifest) = format.load(&args)?;
            let mut build = format.build(timeout)?;
            let mut cert = propose_for(&build, format, graph, manifest, budget)?;
            cert.attach(output)?;
            cert.prepare(&mut build)?;
            verified(&build, &cert, Mode::Verify(path.as_deref().map(Path::new)))
        }
        "replay" => {
            let (dir, paths) = match args.as_slice() {
                [dir] => (dir, None),
                [dir, flag, paths @ ..] if flag == "--source" && !paths.is_empty() => {
                    (dir, Some(paths))
                }
                _ => return Err(Error::new("usage", HELP)),
            };
            if dir.starts_with("--") {
                return Err(Error::new("usage", HELP));
            }
            let cert = Bundle::read_as(format, Path::new(dir), paths)?;
            cert.compare_current(output, paths.is_some())?;
            let mut build = format.build(timeout)?;
            cert.prepare(&mut build)?;
            verified(
                &build,
                &cert,
                Mode::Replay {
                    compare: paths.is_some(),
                },
            )
        }
        _ => Err(Error::new("usage", HELP)),
    }
}
