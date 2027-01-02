//! Additional source bindings for the linked proof driver. Lean always
//! receives the original bytes. No package script, bundler or supplied
//! JavaScript is run by the verifier.
use super::{Bundle, Echo, File, Function, Graph, build, graph_json, model_id};
use crate::{
    Error, HELP, Result, Snapshot, inputs,
    lean::Build,
    package_manifest, sha256,
    whole_file::{Module, embedded},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    time::Duration,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Format {
    Linked,
    Artifact,
    Package,
}

const MODEL: &[Module] = embedded!(
    PackagePath,
    PackageSource,
    PackageArrowGrammar,
    PackageArrow,
    PackageEmitted,
    PackageGraph,
    PackageLists,
    PackageReach,
    PackageLaws,
    PackageClient,
    PackageSearch
);
const AUDIT: &str = include_str!("../lean/PackageAudit.lean");
const INSPECT: &str = include_str!("../lean/PackageInspect.lean");
const REPLAY: &str = concat!(
    include_str!("../lean/PackageReplay.lean"),
    "\n",
    include_str!("../lean/PackageEcho.lean")
);

const GATES: &[&str] = &[
    "JsProof.Package.Arrow.unique",
    "JsProof.Package.Arrow.ordinary",
    "JsProof.Package.Arrow.emitted",
    "JsProof.Package.Arrow.grouped",
    "JsProof.Package.Arrow.restricted_lines",
    "JsProof.Package.Arrow.rejected",
    "JsProof.Package.Emitted.mask_length",
    "JsProof.Package.unique",
    "JsProof.Package.loaded",
    "JsProof.Package.functions",
    "JsProof.Package.complete",
    "JsProof.Package.entry",
    "JsProof.Package.result",
    "JsProof.Package.counterexample",
    "JsProof.Package.publicAPI",
    "JsProof.Package.eachRoute",
    "JsProof.Package.publicName",
    "JsProof.Package.ready",
    "JsProof.Package.sessions",
    "JsProof.Package.sessionsUnique",
];

const GOALS: &[&str] = &[
    "CheckedPackage.binding",
    "CheckedPackage.exactNames",
    "CheckedPackage.result",
    "CheckedPackage.coverage",
    "CheckedPackage.boundary",
    "CheckedPackage.allRoutes",
    "CheckedPackage.dispatch",
    "CheckedPackage.client",
    "CheckedPackage.uniqueObservations",
];

pub(super) type Routes = Vec<(String, String)>;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Api {
    pub(super) subpath: String,
    pub(super) module: String,
    pub(super) name: String,
    pub(super) target: String,
}

impl Format {
    pub(crate) fn profile(self) -> &'static str {
        match self {
            Self::Linked => super::PROFILE,
            Self::Artifact => "artifact-bigint-v1",
            Self::Package => "package-bigint-v1",
        }
    }

    pub(super) fn schema(self) -> &'static str {
        match self {
            Self::Linked => super::SCHEMA,
            Self::Artifact => "js-lean.artifact-bundle/1",
            Self::Package => "js-lean.package-bundle/1",
        }
    }

    pub(super) fn bundle_name(self) -> &'static str {
        match self {
            Self::Linked => "linked.json",
            Self::Artifact => "artifact.json",
            Self::Package => "package-proof.json",
        }
    }

    pub(super) fn report(self) -> &'static str {
        match self {
            Self::Linked => "js-lean.linked-report/1",
            Self::Artifact => "js-lean.artifact-report/1",
            Self::Package => "js-lean.package-report/1",
        }
    }

    pub(super) fn scope(self, mapping: bool) -> &'static str {
        match self {
            Self::Linked if mapping => super::MAP_SCOPE,
            Self::Linked => super::SCOPE,
            Self::Artifact => {
                "The exact emitted ESM file. All declarations meet their contracts, and each public name accepts all arguments of its declared arity and kinds. No original-source equivalence or bundler correctness is assumed."
            }
            Self::Package => {
                "Every declared export route in this closed ESM tree and all its internal functions. Public calls require the specified arity and primitive argument kinds. Installation, scripts and other module loaders are outside the claim."
            }
        }
    }

    pub(super) fn load(self, args: &[String]) -> Result<(Graph, Option<String>)> {
        if args.iter().any(|arg| arg.starts_with("--")) {
            return Err(Error::new("usage", HELP));
        }
        match (self, args) {
            (Self::Linked, _) => Ok((super::load(args)?, None)),
            (Self::Artifact, [source, spec]) => {
                let input = Snapshot::load(Path::new(source), Path::new(spec))?;
                Ok((vec![(input.module, input.source, input.spec)], None))
            }
            (Self::Package, [root]) => {
                let input = package_manifest::discover(Path::new(root))?;
                Ok((input.files, Some(input.manifest)))
            }
            _ => Err(Error::new("usage", HELP)),
        }
    }

    pub(super) fn encode(self, graph: &[File], manifest: Option<&str>) -> Result<(String, Routes)> {
        let (raw, routes) = match (self, graph, manifest) {
            (Self::Linked, _, None) => (graph_json(graph)?, vec![]),
            (Self::Artifact, [unit], None) => {
                graph_json(graph)?;
                (
                    serde_json::to_string(unit)?,
                    vec![(".".to_owned(), unit.0.clone())],
                )
            }
            (Self::Package, _, Some(text)) => {
                let snapshot = package_manifest::Snapshot {
                    manifest: text.to_owned(),
                    files: graph.to_vec(),
                };
                let routes = package_manifest::validate(&snapshot)?;
                (serde_json::to_string(&(text, graph))?, routes)
            }
            _ => return Err(Error::new("invalid-graph", "inconsistent input profile")),
        };
        if raw.len() as u64 > inputs::MAX_CERT {
            return Err(Error::new(
                "input-limit",
                "source inventory exceeds one MiB",
            ));
        }
        Ok((raw, routes))
    }

    pub(super) fn model_id(self) -> String {
        if self == Self::Linked {
            return model_id();
        }
        let mut parts = vec![self.profile().to_owned(), format!("linked={}", model_id())];
        for (name, source) in MODEL.iter().copied().chain([
            ("PackageAudit", AUDIT),
            ("PackageInspect", INSPECT),
            ("PackageReplay", REPLAY),
        ]) {
            parts.push(format!("{name}={}", sha256(source)));
        }
        sha256(&parts.join("\n"))
    }

    pub(super) fn build(self, timeout: Duration) -> Result<Build> {
        let mut b = build(timeout)?;
        if self != Self::Linked {
            b.add_modules(MODEL, AUDIT, GATES)?;
        }
        Ok(b)
    }

    pub(super) fn inspect(self) -> &'static str {
        if self == Self::Linked {
            super::INSPECT
        } else {
            INSPECT
        }
    }

    pub(super) fn replay(self) -> &'static str {
        if self == Self::Linked {
            super::REPLAY
        } else {
            REPLAY
        }
    }

    pub(super) fn goals(self) -> &'static [&'static str] {
        if self == Self::Linked {
            super::GOALS
        } else {
            GOALS
        }
    }
}

impl Bundle {
    pub(super) fn format(&self) -> Result<Format> {
        [Format::Linked, Format::Artifact, Format::Package]
            .into_iter()
            .find(|f| self.profile == f.profile() && self.schema == f.schema())
            .ok_or_else(|| Error::new("invalid-bundle", "unknown input profile"))
    }

    pub(super) fn input(&self) -> Result<(String, Routes)> {
        self.format()?.encode(&self.graph, self.manifest.as_deref())
    }
}

// Compare the kernel's public inventory with the independently decoded
// manifest and the checked declaration set, retaining aliases and paths.
impl Echo {
    pub(super) fn validate_api(
        &self,
        routes: &Routes,
        functions: &BTreeMap<&str, &Function>,
    ) -> Result<()> {
        let fail = || Error::new("audit", "inconsistent exported name, target or route");
        let api = self.public_api.as_deref().ok_or_else(fail)?;
        if api.is_empty() || self.mapping.is_some() {
            return Err(fail());
        }
        let mut keys = BTreeSet::new();
        let mut targets = BTreeSet::new();
        let mut ordered = vec![];
        let mut obligations = BTreeSet::new();
        for a in api {
            if a.name.is_empty()
                || !keys.insert((&a.subpath, &a.name))
                || !routes
                    .iter()
                    .any(|(k, m)| k == &a.subpath && m == &a.module)
                || a.target
                    .split_once("::")
                    .is_none_or(|(file, _)| file != a.module)
                || functions
                    .get(a.target.as_str())
                    .is_none_or(|f| !f.exported || f.pre.as_bool() != Some(true))
            {
                return Err(fail());
            }
            if targets.insert(&a.target) {
                ordered.push(&a.target);
            }
            obligations.insert((&a.subpath, &a.target));
        }
        if ordered.into_iter().ne(self.entry_points.iter()) {
            return Err(fail());
        }
        for (key, module) in routes {
            let mut found = false;
            for f in &self.declarations {
                if f.exported
                    && f.name
                        .split_once("::")
                        .is_some_and(|(file, _)| file == module)
                {
                    found = true;
                    if !obligations.contains(&(key, &f.name)) {
                        return Err(fail());
                    }
                }
            }
            if !found {
                return Err(fail());
            }
        }
        Ok(())
    }
}
