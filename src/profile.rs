//! A profile is chosen at the command line. Neither the program, an
//! expectation file nor a saved proof can switch the trusted checker.
use crate::{
    Build, PROFILE, Report, Result, Snapshot, descent::Descent, inputs, report, values::Values,
    whole_file::WholeFile,
};
use serde_json::Value;
use std::{path::Path, time::Duration};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Profile {
    BigInt,
    Values,
    Descent,
}

impl Profile {
    pub fn name(self) -> &'static str {
        match self {
            Self::BigInt => PROFILE,
            Self::Values => Values::PROFILE,
            Self::Descent => Descent::PROFILE,
        }
    }

    pub fn build(self, timeout: Duration) -> Result<Build> {
        match self {
            Self::BigInt => Build::new(timeout),
            Self::Values => Values::build(timeout),
            Self::Descent => Descent::build(timeout),
        }
    }

    pub fn verify(
        self,
        build: &Build,
        input: &Snapshot,
        case: &str,
        budget: Option<u32>,
        dir: Option<&Path>,
    ) -> Result<Report> {
        match self {
            Self::BigInt => report::verify(build, input, case, budget.unwrap_or(128), dir),
            Self::Values => Values::verify(build, input, case, budget, dir),
            Self::Descent => Descent::verify(build, input, case, budget, dir),
        }
    }

    pub fn load(
        self,
        path: &Path,
        overrides: Option<(&Path, &Path)>,
    ) -> Result<(Snapshot, Vec<Value>, String)> {
        match self {
            Self::BigInt => inputs::load(path, overrides),
            Self::Values => inputs::load_with(path, overrides, Values::identity()),
            Self::Descent => inputs::load_with(path, overrides, Descent::identity()),
        }
    }

    pub fn replay(
        self,
        build: &Build,
        input: &Snapshot,
        case: &str,
        tickets: &[Value],
        digest: &str,
    ) -> Result<Report> {
        match self {
            Self::BigInt => report::replay(build, input, case, tickets, digest),
            Self::Values => Values::replay(build, input, case, tickets, digest),
            Self::Descent => Descent::replay(build, input, case, tickets, digest),
        }
    }
}
