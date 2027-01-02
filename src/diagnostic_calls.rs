//! Attach clickable ranges to the calls still active when the machine
//! entered the failing call. Never infer ancestry by searching the text.
use super::{File, Span, local, mapped, offset, position, row, span};
use serde_json::{Value, json};

pub(super) enum Sources<'a> {
    Single(&'a File, &'a [Value]),
    Graph(&'a [File], &'a Value),
}

pub(super) struct Calls {
    pub primary: Span,
    pub spelling: String,
    pub argument: Option<String>,
    pub callers: Vec<Value>,
}

impl Sources<'_> {
    fn file(&self, id: &str) -> Option<&File> {
        match self {
            Self::Single(file, _) => Some(file),
            Self::Graph(files, _) => row(files, id),
        }
    }

    fn call(&self, from: &str, to: &str, pos: usize) -> Option<(Span, String)> {
        let file = self.file(from)?;
        let decls = match self {
            Self::Single(_, claims) => *claims,
            Self::Graph(_, data) => data["declarations"].as_array()?.as_slice(),
        };
        let owner = decls.iter().find(|f| f["name"] == from)?;
        let start = offset(owner)?;
        if pos <= start || !decls.iter().any(|f| f["name"] == to) {
            return None;
        }
        let name = span::token(&file.0, &file.1, pos)?;
        let spelled = file.1.get(pos..name.end_offset)?;
        let mapped_call = match self {
            Self::Graph(_, data) if data["mapping"]["name"] == from => {
                let m = &data["mapping"];
                if m["target"] != to
                    || m["callback"] != spelled
                    || position(m, "callbackOffset") != Some(pos)
                {
                    return None;
                }
                Some(mapped(file, m, from)?)
            }
            Self::Graph(_, data) if file.0 != self.file(to)?.0 => {
                data["imports"].as_array()?.iter().find(|link| {
                    link["module"] == file.0 && link["local"] == spelled && link["target"] == to
                })?;
                None
            }
            _ if local(to) == spelled => None,
            _ => return None,
        };
        let place = mapped_call.or_else(|| span::call(&file.0, &file.1, pos))?;
        let declared = super::declaration(file, owner)?;
        if place.offset < declared.end_offset
            || decls.iter().any(|other| {
                let Some(i) = offset(other) else { return false };
                i > start
                    && i < place.end_offset
                    && other["name"]
                        .as_str()
                        .and_then(|id| self.file(id))
                        .is_some_and(|f| f.0 == file.0)
            })
        {
            return None;
        }
        Some((place, spelled.to_owned()))
    }

    pub(super) fn locate(&self, site: &Value, entry: &str, target: &str) -> Option<Calls> {
        let frames = site["frames"].as_array()?;
        let stack = site["stack"].as_array()?;
        if frames.len() != stack.len()
            || stack.first()?.as_str()? != entry
            || site["caller"] != *stack.last()?
            || site["target"] != target
            || offset(frames.last()?)? != offset(site)?
        {
            return None;
        }
        let mut callers = Vec::new();
        for (index, hop) in frames.iter().enumerate() {
            let from = stack[index].as_str()?;
            let to = match stack.get(index + 1) {
                Some(id) => id.as_str()?,
                None => target,
            };
            if hop["caller"] != from || hop["target"] != to {
                return None;
            }
            let (place, spelling) = self.call(from, to, offset(hop)?)?;
            if index + 1 == frames.len() {
                let file = self.file(from)?;
                let text = file.1.get(place.offset..place.end_offset)?;
                let argument = text
                    .split_once('(')
                    .and_then(|(_, args)| args.strip_suffix(')'))
                    .map(str::trim)
                    .filter(|arg| {
                        !arg.is_empty()
                            && arg
                                .chars()
                                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$'))
                    })
                    .map(str::to_owned);
                return Some(Calls {
                    primary: place,
                    spelling,
                    argument,
                    callers,
                });
            }
            callers.push(json!({"caller":from,"target":to,"location":place,
                "label":format!("called from {}", local(from))}));
        }
        None
    }
}
