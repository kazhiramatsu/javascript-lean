//! Only reviewed sources embedded into this executable enter the Lean build.
//! Each invocation gets a fresh directory. No caller-supplied .olean or script
//! is on the search path.
use crate::{Error, Result, Snapshot, sha256};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs::{self, File},
    path::Path,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};
use tempfile::{TempDir, tempdir};

pub const TOOLCHAIN: &str = include_str!("../lean-toolchain");
const MODULES: &[(&str, &str)] = &[
    ("Core", include_str!("../seed/Core.lean")),
    ("ShortCircuit", include_str!("../seed/ShortCircuit.lean")),
    ("Bridge", include_str!("../seed/Bridge.lean")),
    ("Syntax", include_str!("../lean/Syntax.lean")),
    ("Source", include_str!("../lean/Source.lean")),
    ("Contract", include_str!("../lean/Contract.lean")),
    ("Frontend", include_str!("../lean/Frontend.lean")),
    ("Machine", include_str!("../lean/Machine.lean")),
    (
        "Correspondence",
        include_str!("../lean/Correspondence.lean"),
    ),
    ("Embedding", include_str!("../lean/Embedding.lean")),
    ("Contracts", include_str!("../lean/Contracts.lean")),
    ("Certificate", include_str!("../lean/Certificate.lean")),
    ("Protocol", include_str!("../lean/Protocol.lean")),
];
const AUDIT: &str = include_str!("../lean/Audit.lean");
const INSTANCE: &str = include_str!("../lean/Instance.lean");
const REPLAY: &str = include_str!("../lean/Replay.lean");
const INDIVIDUAL: &str = include_str!("../lean/Individual.lean");
const INSPECT: &str = include_str!("../lean/Inspect.lean");
const GATES: &[&str] = &[
    "Gates.names",
    "Gates.simulate",
    "Gates.m0",
    "Gates.jscert_and",
    "Gates.truncate",
    "Gates.arithmetic",
    "Gates.one_step",
    "Gates.unique_step",
    "Gates.sound",
    "Gates.complete",
    "Gates.monotone",
    "Gates.deterministic",
    "Gates.prefixes",
    "Gates.history",
    "Gates.calls",
    "Gates.isolation",
    "Gates.reproduce",
    "Gates.independence",
    "Gates.post_unique",
    "Gates.refute",
    "Gates.inputs",
    "Gates.certify",
    "Gates.file_verdict",
];
pub const GOAL: &str = "Checked.module_claims";
pub const FILE_GOAL: &str = "Checked.file_result";
pub const ONE: &str = "Checked.individual";
const OUTPUT_LIMIT: u64 = 1 << 20;
pub type Audit = BTreeMap<String, Vec<String>>;

pub fn model_id() -> String {
    let parts: Vec<_> = MODULES
        .iter()
        .copied()
        .chain([
            ("Audit", AUDIT),
            ("Instance", INSTANCE),
            ("Replay", REPLAY),
            ("Individual", INDIVIDUAL),
            ("toolchain", TOOLCHAIN),
        ])
        .map(|(name, content)| format!("{name}={}", sha256(content)))
        .collect();
    sha256(&parts.join("\n"))
}

pub(crate) fn audit(lines: &str, expected: &[&str]) -> Result<Audit> {
    if expected.is_empty() || expected.contains(&"") {
        return Err(Error::new("audit", "empty theorem inventory or name"));
    }
    let mut entries = BTreeMap::new();
    for line in lines.lines() {
        let (name, deps) = line
            .strip_prefix('\'')
            .and_then(|s| s.split_once("' "))
            .ok_or_else(|| Error::new("audit", "unexpected Lean output"))?;
        let axioms = match deps {
            "does not depend on any axioms" => vec![],
            "depends on axioms: [propext]" => vec![String::from("propext")],
            _ => {
                return Err(Error::new(
                    "audit",
                    format!("unapproved dependencies for {name}"),
                ));
            }
        };
        if !expected.contains(&name) || entries.insert(name.into(), axioms).is_some() {
            return Err(Error::new(
                "audit",
                format!("duplicate or unexpected theorem {name}"),
            ));
        }
    }
    if entries.len() != expected.len() {
        return Err(Error::new("audit", "incomplete theorem inventory"));
    }
    Ok(entries)
}

pub fn execute(cmd: &mut Command, cwd: &Path, timeout: Duration, stage: &str) -> Result<String> {
    execute_with(cmd, cwd, timeout, stage, |_| None)
}

// A structured message can explain an ordinary compiler failure. It
// can never convert a failed command into successful output.
fn execute_with(
    cmd: &mut Command,
    cwd: &Path,
    timeout: Duration,
    stage: &str,
    explain: impl FnOnce(&str) -> Option<Error>,
) -> Result<String> {
    // Files instead of pipes so a full stderr pipe cannot defeat the deadline.
    let stdout = cwd.join("stdout.log");
    let stderr = cwd.join("stderr.log");
    let mut child = cmd
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(File::create(&stdout)?)
        .stderr(File::create(&stderr)?)
        .spawn()
        .map_err(|e| Error::new("tool-failure", format!("{stage} {e}")))?;
    let begin = Instant::now();
    let status = loop {
        let status = child.try_wait()?;
        let overflow = stdout.metadata()?.len() + stderr.metadata()?.len() > OUTPUT_LIMIT;
        if overflow || begin.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(Error::new(
                if overflow { "output-limit" } else { "timeout" },
                stage,
            ));
        }
        if let Some(status) = status {
            break status;
        }
        thread::sleep(Duration::from_millis(5));
    };
    let out = fs::read_to_string(stdout)?;
    let err = fs::read_to_string(stderr)?;
    if !status.success() || !err.is_empty() {
        if status.code() == Some(1)
            && err.is_empty()
            && let Some(e) = explain(&out)
        {
            return Err(e);
        }
        let code = if status.code().is_none() {
            "interrupted"
        } else if matches!(
            stage,
            "Replay" | "Individual" | "ValueReplay" | "DescentReplay"
        ) && err.is_empty()
        {
            "proof-unchecked"
        } else {
            "tool-failure"
        };
        let detail = format!("{err}{out}")
            .lines()
            .next()
            .unwrap_or("")
            .chars()
            .take(240)
            .collect::<String>();
        return Err(Error::new(code, format!("{stage} ({status}) {detail}")));
    }
    Ok(out)
}

pub struct Build {
    dir: TempDir,
    compiled: std::collections::BTreeSet<String>,
    pub version: String,
    pub gates: Audit,
    pub cold_ms: u128,
    pub timeout: Duration,
}

impl Build {
    pub fn new(timeout: Duration) -> Result<Self> {
        Self::for_modules(timeout, MODULES, AUDIT, GATES)
    }

    // The caller selects a fixed, embedded inventory. A bundle never
    // supplies code, file names or the list of required theorems.
    pub(crate) fn for_modules(
        timeout: Duration,
        modules: &'static [(&'static str, &'static str)],
        audit_source: &'static str,
        gates: &[&str],
    ) -> Result<Self> {
        let mut build = Self {
            dir: tempdir()?,
            compiled: Default::default(),
            version: String::new(),
            gates: Audit::new(),
            cold_ms: 0,
            timeout,
        };
        build.add_modules(modules, audit_source, gates)?;
        Ok(build)
    }

    // Share the already audited imports with an optional, embedded model.
    // On failure the caller discards the whole build.
    pub(crate) fn add_modules(
        &mut self,
        modules: &'static [(&'static str, &'static str)],
        audit_source: &'static str,
        gates: &[&str],
    ) -> Result<()> {
        let start = Instant::now();
        if modules.is_empty() || audit_source.trim().is_empty() || gates.is_empty() {
            return Err(Error::new("audit", "missing modules or theorem audit"));
        }
        if gates.iter().any(|g| self.gates.contains_key(*g)) {
            return Err(Error::new("audit", "repeated theorem across module groups"));
        }
        // All files live in one directory, including on case-insensitive
        // file systems. Reserve the name of the final audit script.
        for (i, &(name, _)) in modules.iter().enumerate() {
            if name.is_empty()
                || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                || name.eq_ignore_ascii_case("Audit")
                || self.compiled.contains(&name.to_ascii_lowercase())
                || modules[..i]
                    .iter()
                    .any(|(n, _)| n.eq_ignore_ascii_case(name))
            {
                return Err(Error::new("audit", "invalid or repeated module name"));
            }
        }
        let root = self.dir.path();
        if self.version.is_empty() {
            fs::write(root.join("lean-toolchain"), TOOLCHAIN)?;
            self.version = self
                .lean(root, "version", &["--version"])?
                .trim()
                .to_owned();
            let version = TOOLCHAIN
                .trim()
                .strip_prefix("leanprover/lean4:v")
                .ok_or_else(|| Error::new("version", "invalid toolchain pin"))?;
            if !self
                .version
                .starts_with(&format!("Lean (version {version},"))
            {
                return Err(Error::new("version", &self.version));
            }
        }
        for &(name, text) in modules {
            self.compiled.insert(name.to_ascii_lowercase());
            let file = format!("{name}.lean");
            fs::write(root.join(&file), text)?;
            let out = self.lean(root, name, &["-o", &format!("{name}.olean"), &file])?;
            if !out.is_empty() {
                return Err(Error::new(
                    "audit",
                    format!("unexpected output from {name}"),
                ));
            }
        }
        fs::write(root.join("Audit.lean"), audit_source)?;
        let additions = audit(&self.lean(root, "Audit", &["Audit.lean"])?, gates)?;
        self.gates.extend(additions);
        self.cold_ms += start.elapsed().as_millis();
        Ok(())
    }

    pub fn lean(&self, cwd: &Path, stage: &str, args: &[&str]) -> Result<String> {
        self.lean_with(cwd, stage, args, |_| None)
    }

    pub(crate) fn lean_with(
        &self,
        cwd: &Path,
        stage: &str,
        args: &[&str],
        explain: impl FnOnce(&str) -> Option<Error>,
    ) -> Result<String> {
        let mut cmd = Command::new("lean");
        let path = std::env::join_paths([self.dir.path(), cwd])
            .map_err(|_| Error::new("unsafe-path", "invalid build directory"))?;
        cmd.args(["-j1", "-M1024", "-DwarningAsError=true"])
            .args(args)
            .env("LEAN_NUM_THREADS", "1")
            .env("LEAN_PATH", path)
            .env_remove("LEAN_SRC_PATH")
            .env_remove("LEAN_SYSROOT");
        execute_with(&mut cmd, cwd, self.timeout, stage, explain)
    }

    pub fn job(&self, input: &Snapshot) -> Result<TempDir> {
        let dir = tempfile::tempdir_in(self.dir.path())?;
        for (name, text) in [
            ("module.txt", input.module.as_str()),
            ("source.mjs", &input.source),
            ("contract.json", &input.spec),
            ("lean-toolchain", TOOLCHAIN),
        ] {
            fs::write(dir.path().join(name), text)?;
        }
        Ok(dir)
    }

    pub fn inspect(&self, input: &Snapshot, budget: u32) -> Result<Value> {
        let job = self.job(input)?;
        fs::write(job.path().join("Inspect.lean"), INSPECT)?;
        let out = self.lean(
            job.path(),
            "Inspect",
            &["--run", "Inspect.lean", &budget.to_string()],
        )?;
        Ok(serde_json::from_str(&out)?)
    }

    pub fn check(
        &self,
        input: &Snapshot,
        tickets: &[Value],
        index: Option<usize>,
    ) -> Result<(Vec<Value>, Audit, Value)> {
        if tickets.is_empty()
            || tickets.iter().any(|t| {
                t["bound"]
                    .as_u64()
                    .is_none_or(|n| n > u64::from(crate::MAX_BUDGET))
            })
        {
            return Err(Error::new(
                "invalid-proof",
                "empty inventory or invalid bound",
            ));
        }
        let job = self.job(input)?;
        let cwd = job.path();
        fs::write(cwd.join("Instance.lean"), INSTANCE)?;
        fs::write(cwd.join("tickets.json"), serde_json::to_vec(tickets)?)?;
        if !self
            .lean(
                cwd,
                "Instance",
                &["-o", "Instance.olean", "./Instance.lean"],
            )?
            .is_empty()
        {
            return Err(Error::new("audit", "unexpected output from input binding"));
        }
        let (name, source, goals): (_, _, &[&str]) = if let Some(i) = index {
            fs::write(cwd.join("index.txt"), i.to_string())?;
            ("Individual", INDIVIDUAL, &["Checked.binding", ONE])
        } else {
            ("Replay", REPLAY, &["Checked.binding", GOAL, FILE_GOAL])
        };
        let filename = format!("./{name}.lean");
        fs::write(cwd.join(&filename), source)?;
        let out = self.lean(cwd, name, &[&filename])?;
        let (lines, data) = out
            .split_once("\ndata ")
            .ok_or_else(|| Error::new("audit", "missing checked data"))?;
        let mut gates = self.gates.clone();
        gates.extend(audit(lines, goals)?);
        let echo: Value = serde_json::from_str(data)?;
        let declarations = echo["declarations"]
            .as_array()
            .ok_or_else(|| Error::new("audit", "missing parsed declarations"))?;
        if echo["tickets"].as_array().map(Vec::as_slice) != Some(tickets)
            || echo["allProved"] != tickets.iter().all(|t| t["verdict"] == "proved")
            || match index {
                None => declarations.len() != tickets.len(),
                Some(i) => {
                    tickets.len() != 1
                        || declarations.get(i).is_none_or(|d| {
                            d["name"] != tickets[0]["name"] || d["offset"] != tickets[0]["offset"]
                        })
                }
            }
        {
            return Err(Error::new(
                "audit",
                "reified goals do not match submitted tickets",
            ));
        }
        // Display data travels separately from the checked inventories.
        Ok((declarations.clone(), gates, echo["expected"].clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parser_regressions_and_independent_example_goals() -> Result<()> {
        let build = Build::new(Duration::from_secs(90))?;
        let input = Snapshot::load(
            Path::new("examples/guarded.mjs"),
            Path::new("examples/guarded.spec.json"),
        )?;
        let job = build.job(&input)?;
        let cwd = job.path();
        fs::write(
            cwd.join("Reject.lean"),
            include_str!("../tests/Reject.lean"),
        )?;
        assert!(build.lean(cwd, "Reject", &["./Reject.lean"])?.is_empty());
        fs::write(cwd.join("Instance.lean"), INSTANCE)?;
        fs::write(cwd.join("tickets.json"), "[]")?;
        assert!(
            build
                .lean(
                    cwd,
                    "Instance",
                    &["-o", "Instance.olean", "./Instance.lean"]
                )?
                .is_empty()
        );
        fs::write(
            cwd.join("Guarded.lean"),
            include_str!("../tests/Guarded.lean"),
        )?;
        let transcript = build.lean(cwd, "Guarded", &["./Guarded.lean"])?;
        audit(
            &transcript,
            &[
                "Example.declarations",
                "Example.quotient_pre",
                "Example.quotient_all",
                "Example.guarded_all",
                "Example.guard_establishes_pre",
                "Example.eager_zero",
            ],
        )?;
        Ok(())
    }
    #[test]
    fn closed_audit() {
        let good = "'Gates.sound' depends on axioms: [propext]";
        let names = ["Gates.sound"];
        assert!(audit(good, &names).is_ok());
        assert!(audit("", &[]).is_err());
        assert!(audit("'' does not depend on any axioms", &[""]).is_err());
        assert!(audit(good, &["Gates.sound", "Gates.sound"]).is_err());
        assert!(audit(good, &["Gates.sound", "Gates.complete"]).is_err());
        for bad in [
            "sorryAx",
            "propext, Classical.choice",
            "native_decide",
            "extra",
        ] {
            assert!(audit(&good.replace("propext", bad), &names).is_err());
        }
        for bad in [
            "".into(),
            format!("{good}\n{good}"),
            format!("{good}\nextra"),
            good.replace("sound", "other"),
        ] {
            assert!(audit(&bad, &names).is_err());
        }
    }

    #[test]
    fn invalid_inventories_fail_before_invoking_lean() {
        const BAD_MODULES: &[&[(&str, &str)]] = &[
            &[],
            &[("", "")],
            &[("../Outside", "")],
            &[("Some/Path", "")],
            &[("aUDIT", "")],
            &[("Core", ""), ("core", "")],
        ];
        for modules in BAD_MODULES {
            let result = Build::for_modules(Duration::ZERO, modules, AUDIT, GATES);
            assert_eq!(result.err().unwrap().code, "audit");
        }
        for (source, gates) in [("  ", GATES), (AUDIT, &[][..])] {
            let result = Build::for_modules(Duration::ZERO, MODULES, source, gates);
            assert_eq!(result.err().unwrap().code, "audit");
        }
    }
}
