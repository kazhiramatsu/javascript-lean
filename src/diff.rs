//! Independent finite measurements. Only the bundled reference program runs
//! under Node. Lean receives inputs, never the reference results or case file.
use crate::{
    Error, Result, Snapshot,
    lean::{Build, execute},
    report::Report,
    sha256,
};
use serde_json::{Value, json};
use std::{collections::BTreeSet, fs, process::Command};

const ORACLE: &str = include_str!("../tests/reference.mjs");
const OBSERVER: &str = include_str!("../lean/Observe.lean");
const RULES: [&str; 27] = [
    "lit",
    "var",
    "neg",
    "bin",
    "cond",
    "bind",
    "call",
    "firstArg",
    "nextArg",
    "enterBody",
    "localValue",
    "negative",
    "yes",
    "no",
    "andSkip",
    "andNext",
    "orSkip",
    "orNext",
    "strict",
    "apply",
    "abrupt",
    "add",
    "sub",
    "mul",
    "zero",
    "div",
    "eq",
];

const MODULES: &[(&str, &str, &str, &[&str])] = &[
    (
        "guarded.mjs",
        include_str!("../examples/guarded.mjs"),
        include_str!("../examples/guarded.spec.json"),
        &["quotient", "guarded", "eager"],
    ),
    (
        "operations.mjs",
        include_str!("../tests/operations.mjs"),
        include_str!("../tests/operations.spec.json"),
        &[
            "id",
            "fixed",
            "pick",
            "choose",
            "orElse",
            "arithmetic",
            "lastThrows",
            "firstThrows",
            "both",
        ],
    ),
];

fn malformed() -> Error {
    Error::new(
        "observation-inventory",
        "incomplete, duplicate or malformed observation",
    )
}

pub fn run(build: &Build, seed: u32) -> Result<Report> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("reference.mjs"), ORACLE)?;
    let js: Value = serde_json::from_str(&execute(
        Command::new("node")
            .args(["reference.mjs", &seed.to_string()])
            .env_remove("NODE_OPTIONS")
            .env_remove("NODE_PATH"),
        dir.path(),
        build.timeout,
        "Node observations",
    )?)?;
    let rows = js["rows"].as_array().ok_or_else(malformed)?;
    if js["seed"] != seed || rows.len() != 177 {
        return Err(malformed());
    }
    let mut observations = Vec::new();
    let mut ids = BTreeSet::new();
    let mut covered = BTreeSet::new();
    let mut differences = Vec::new();
    let mut inputs = Vec::new();
    for &(module, src, spec, names) in MODULES {
        let input = Snapshot {
            module: module.into(),
            source: src.into(),
            spec: spec.into(),
            paths: None,
        };
        inputs.push(input.summary());
        let job = build.job(&input)?;
        let group: Vec<_> = rows.iter().filter(|v| v["module"] == module).collect();
        for &name in names {
            let expected = if name == "fixed" { 1 } else { 16 };
            if group.iter().filter(|v| v["name"] == name).count() != expected {
                return Err(malformed());
            }
        }
        let requests = group
            .iter()
            .map(|row| json!({"name":row["name"],"args":row["args"]}))
            .collect::<Vec<_>>();
        fs::write(
            job.path().join("observations.json"),
            serde_json::to_vec(&requests)?,
        )?;
        fs::write(job.path().join("Observe.lean"), OBSERVER)?;
        let out = build.lean(job.path(), "Observe", &["--run", "Observe.lean"])?;
        let actual: Vec<Value> = serde_json::from_str(&out)?;
        if actual.len() != group.len() {
            return Err(malformed());
        }
        for (js, lean) in group.iter().zip(&actual) {
            let name = js["name"].as_str().ok_or_else(malformed)?;
            let id = format!("{module}:{name}{}", js["args"]);
            if !ids.insert(id.clone())
                || js["name"] != lean["name"]
                || js["args"] != lean["args"]
                || !lean["pre"].is_boolean()
                || !js["calls"].is_array()
                || !js["completion"].is_object()
            {
                return Err(malformed());
            }
            for rule in lean["rules"].as_array().ok_or_else(malformed)? {
                let tag = rule.as_str().ok_or_else(malformed)?;
                if !RULES.contains(&tag) {
                    return Err(malformed());
                }
                covered.insert(tag.to_owned());
            }
            let same = js["completion"] == lean["completion"] && js["calls"] == lean["calls"];
            if !same {
                differences.push(id.clone());
            }
            observations.push(
                json!({"id":id,"module":module,"name":name,"args":js["args"],
                "pre":lean["pre"],"rules":lean["rules"],"match":same,
                "node":{"completion":js["completion"],"calls":js["calls"]},
                "lean":{"completion":lean["completion"],"calls":lean["calls"]}}),
            );
        }
    }
    if observations.len() != rows.len() || covered.len() != RULES.len() {
        return Err(malformed());
    }
    let code = u8::from(!differences.is_empty());
    Ok(Report {
        code,
        json: json!({
            "schema":"js-lean.differential/1","suite":"bigint","ok":code==0,
            "run":{"seed":seed,"threads":1,"node":js["node"],"lean":build.version,"oracleSha256":sha256(ORACLE),
                "observerSha256":sha256(OBSERVER),"model":crate::lean::model_id()},
            "inputs":inputs,"observations":observations,"differences":differences,
            "rules":{"total":RULES.len(),"exercised":covered},
            "summary":{"planned":rows.len(),"matches":rows.len()-differences.len(),
                "known":0,"new":differences.len(),"unsupported":0,"failed":0},
        }),
    })
}
