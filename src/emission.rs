//! Optional source-to-output proof. Names inferred from a bundler's output
//! are checked as a bijective renaming of a closed subset, including
//! callees in branches that no individual test ran. The source proof
//! still covers every declaration, including any omitted from the output.
use super::{Bundle, Echo, Format, distribution::Api};
use crate::{
    Error, HELP, Result, argument, inputs,
    lean::Build,
    sha256,
    whole_file::{Module, embedded},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

const MODEL: &[Module] = embedded!(
    PackageRenameSyntax,
    PackageRenameCheck,
    PackageRenameState,
    PackageRenameExec,
    PackageRename,
    PackagePrune,
    PackagePruneState,
    PackagePruneExec,
    PackagePruneClient,
    PackagePruneReachEdges,
    PackagePruneReachWork,
    PackagePruneReach,
    PackagePairing,
    PackageBridgeSpec,
    PackageBridgeCompare,
    PackageBridgeValid,
    PackageBridge,
    PackagePruneBridge,
    PackageAlignment,
    PackageMismatch
);
const DIAGNOSE: &str = include_str!("../lean/PackageDiagnose.lean");
const AUDIT: &str = include_str!("../lean/PackageComparisonAudit.lean");
const REPLAY: &str = concat!(
    "import PackageBridge\nimport PackageAlignment\n",
    include_str!("../lean/PackageReplay.lean"),
    "\n",
    include_str!("../lean/PackageMatched.lean")
);
const GATES: &[&str] = &[
    "JsProof.PackageRename.sameLocal_iff",
    "JsProof.PackageRename.freshLocal_iff",
    "JsProof.PackageRename.Environments.extend",
    "JsProof.PackageRename.Environments.parameters",
    "JsProof.PackageRename.expression",
    "JsProof.PackageRename.function",
    "JsProof.PackageRename.ticks",
    "JsProof.PackageRename.step",
    "JsProof.PackageRename.step_back",
    "JsProof.PackageRename.checked",
    "JsProof.PackageRename.execution_iff",
    "JsProof.PackageRename.run_eq",
    "JsProof.PackageRename.verified",
    "JsProof.Package.Bridge.bound",
    "JsProof.Package.Bridge.Bound.toSource",
    "JsProof.Package.Bridge.Bound.toBundle",
    "JsProof.Package.Bridge.Bound.valid",
    "JsProof.Package.Bridge.Bound.execution",
    "JsProof.Package.Bridge.Bound.verified",
    "JsProof.PackagePrune.checked",
    "JsProof.PackagePrune.static",
    "JsProof.PackagePrune.Checked.root",
    "JsProof.PackagePrune.Checked.callee",
    "JsProof.PackagePrune.Checked.step_iff",
    "JsProof.PackagePrune.Checked.path_iff",
    "JsProof.PackagePrune.Checked.execution_iff",
    "JsProof.PackagePrune.Checked.run_eq",
    "JsProof.PackagePrune.Checked.reach_iff",
    "JsProof.PackagePrune.Checked.respect_iff",
    "JsProof.PackagePrune.Checked.valid_iff",
    "JsProof.PackagePrune.Checked.counterexample_iff",
    "JsProof.PackagePrune.view_api",
    "JsProof.PackagePrune.view_dispatch",
    "JsProof.PackagePrune.Checked.session_iff",
    "JsProof.PackagePrune.Checked.contract_iff",
    "JsProof.PackagePrune.bound_iff",
    "JsProof.PackagePrune.Bound.toSource",
    "JsProof.PackagePrune.Bound.toBundle",
    "JsProof.PackagePrune.Bound.execution",
    "JsProof.PackagePrune.Bound.verified",
    "JsProof.PackagePrune.Bound.valid",
    "JsProof.PackagePrune.closed_iff",
    "JsProof.PackagePrune.check_iff",
    "JsProof.PackagePrune.reachable_distinct",
    "JsProof.PackagePrune.reachable_iff",
    "JsProof.PackagePrune.minimal",
    "JsProof.PackagePrune.reachable_checked",
    "JsProof.PackagePrune.reachable_check_iff",
    "JsProof.PackagePrune.route",
];
const GOALS: &[&str] = &[
    "CheckedEmission.binding",
    "CheckedEmission.retained",
    "CheckedEmission.omitted",
    "CheckedEmission.original",
    "CheckedEmission.emitted",
    "CheckedEmission.nonempty",
    "CheckedEmission.same",
    "CheckedEmission.correct",
    "CheckedEmission.internal",
];

fn model_id() -> String {
    let mut parts = vec![Format::Package.model_id(), sha256(DIAGNOSE)];
    for (name, src) in MODEL
        .iter()
        .copied()
        .chain([("PackageComparisonAudit", AUDIT), ("MatchedReplay", REPLAY)])
    {
        parts.push(format!("{name}={}", sha256(src)));
    }
    sha256(&parts.join("\n"))
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(super) struct Output {
    subpath: String,
    file: String,
    source: String,
    source_sha256: String,
    model_sha256: String,
}

impl Output {
    pub(super) fn take(format: Format, args: &mut Vec<String>) -> Result<Option<Self>> {
        let subpath = argument(args, "--subpath")?;
        let Some(path) = argument(args, "--emitted")? else {
            if subpath.is_some() {
                return Err(Error::new("usage", "--subpath requires --emitted"));
            }
            return Ok(None);
        };
        if format != Format::Package {
            return Err(Error::new("usage", HELP));
        }
        let path = Path::new(&path);
        let file = path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| inputs::valid_module(s))
            .ok_or_else(|| {
                Error::new(
                    "unsupported-extension",
                    "expected a single .js or .mjs output",
                )
            })?;
        let source = inputs::read(path)?;
        Ok(Some(Self {
            subpath: subpath.unwrap_or_else(|| ".".into()),
            file: file.to_owned(),
            source_sha256: sha256(&source),
            source,
            model_sha256: model_id(),
        }))
    }

    pub(super) fn diagnose(
        &self,
        build: &Build,
        dir: &Path,
        graph: &super::Graph,
    ) -> Result<Option<Error>> {
        std::fs::write(dir.join("PackageDiagnose.lean"), DIAGNOSE)?;
        let report = build.lean(dir, "PackageDiagnose", &["./PackageDiagnose.lean"])?;
        let value: Value = serde_json::from_str(&report)?;
        if !value.is_object() {
            return Ok(None);
        }
        let mut err = Error::new(
            value["code"].as_str().unwrap_or("program-mismatch"),
            value["message"]
                .as_str()
                .unwrap_or("output comparison failed"),
        );
        crate::diagnostics::emitted(&mut err, &self.file, &self.source, graph, &value);
        Ok(Some(err))
    }

    pub(super) fn raw(&self) -> Result<String> {
        Ok(serde_json::to_string(&(
            &self.subpath,
            &self.file,
            &self.source,
        ))?)
    }

    fn validate(&self, cert: &Bundle) -> Result<()> {
        if cert.format()? != Format::Package
            || !inputs::valid_module(&self.file)
            || self.source.len() as u64 > inputs::MAX_INPUT
            || sha256(&self.source) != self.source_sha256
            || self.model_sha256 != model_id()
        {
            return Err(Error::new(
                "invalid-bundle",
                "inconsistent emitted file, digest or comparison model",
            ));
        }
        if !cert
            .input()?
            .1
            .iter()
            .any(|(route, _)| route == &self.subpath)
        {
            return Err(Error::new(
                "invalid-export",
                "the selected subpath is not public",
            ));
        }
        Ok(())
    }
}

impl Bundle {
    pub(super) fn attach(&mut self, emitted: Option<Output>) -> Result<()> {
        if let Some(output) = &emitted {
            output.validate(self)?;
        }
        self.emitted = emitted;
        Ok(())
    }

    pub(super) fn prepare(&self, build: &mut Build) -> Result<()> {
        if self.emitted.is_some() {
            build.add_modules(MODEL, AUDIT, GATES)?;
        }
        Ok(())
    }

    pub(super) fn script(&self) -> Result<&'static str> {
        if self.emitted.is_some() {
            Ok(REPLAY)
        } else {
            Ok(self.format()?.replay())
        }
    }

    pub(super) fn goals(&self) -> Result<Vec<&'static str>> {
        let mut expected = self.format()?.goals().to_vec();
        if self.emitted.is_some() {
            expected.extend_from_slice(GOALS);
        }
        Ok(expected)
    }

    pub(super) fn compare_current(&self, current: Option<Output>, source: bool) -> Result<()> {
        if current.is_some() && !source {
            return Err(Error::new(
                "usage",
                "replay --emitted requires --source ROOT",
            ));
        }
        if source && current != self.emitted {
            return Err(Error::new(
                "input-mismatch",
                "selected subpath, emitted file name or bytes changed or missing",
            ));
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(super) struct Comparison {
    input: String,
    bindings: Vec<(String, String)>,
    omitted: Vec<String>,
    public_api: Vec<Api>,
}

impl Echo {
    pub(super) fn match_output(&self, cert: &Bundle) -> Result<()> {
        let fail = || Error::new("audit", "missing or inconsistent output comparison");
        let (output, pair) = match (&cert.emitted, &self.comparison) {
            (None, None) => return Ok(()),
            (Some(output), Some(pair)) => (output, pair),
            _ => return Err(fail()),
        };
        if pair.input != output.raw()?
            || pair.bindings.is_empty()
            || pair.bindings.len() + pair.omitted.len() != self.declarations.len()
        {
            return Err(fail());
        }
        let mut names = BTreeMap::new();
        let mut used = BTreeSet::new();
        for (left, right) in &pair.bindings {
            if names.insert(left, right).is_some()
                || !used.insert(right)
                || right.split_once("::").is_none_or(|(file, local)| {
                    file != output.file || local.is_empty() || local.contains("::")
                })
            {
                return Err(fail());
            }
        }
        // An ordered partition prevents silently losing a declaration
        // from the public report even when the two files differ in size.
        if !self
            .declarations
            .iter()
            .map(|f| &f.name)
            .filter(|id| !names.contains_key(*id))
            .eq(pair.omitted.iter())
        {
            return Err(fail());
        }
        let mut public = BTreeMap::new();
        for a in self.public_api.as_deref().ok_or_else(fail)? {
            if a.subpath == output.subpath {
                let target = names.get(&a.target).ok_or_else(fail)?;
                if public.insert(&a.name, *target).is_some() {
                    return Err(fail());
                }
            }
        }
        if public.is_empty() || public.len() != pair.public_api.len() {
            return Err(fail());
        }
        for a in &pair.public_api {
            if a.subpath != "."
                || a.module != output.file
                || public.remove(&a.name) != Some(&a.target)
            {
                return Err(fail());
            }
        }
        Ok(())
    }

    pub(super) fn emission_report(&self, cert: &Bundle) -> Option<Value> {
        let output = cert.emitted.as_ref()?;
        let pair = self.comparison.as_ref()?;
        Some(json!({
            "subpath":output.subpath,"module":output.file,"bytes":output.source.len(),
            "sha256":output.source_sha256,"modelSha256":output.model_sha256,
            "publicApi":pair.public_api,"bindings":pair.bindings,"omitted":pair.omitted,
            "scope":"Ordinary calls to this subpath, their completions and internal calls in the pure ESM model. Function reflection and construction are outside the claim.",
            "equivalent":true,"contractsProved":self.all_proved
        }))
    }
}
