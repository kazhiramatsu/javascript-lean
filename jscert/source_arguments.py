"""Check each strict arguments constructor rule, its heap contents and the parsed body."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceArgumentsLayout", "JSourceArgumentsDefine", "JSourceArgumentsAllocate",
    "JSourceArgumentsLength", "JSourceArgumentsKeys", "JSourceArgumentsCallee",
    "JSourceArgumentsCaller", "JSourceArgumentsCursor", "JSourceArgumentsStop",
    "JSourceArgumentsResume", "JSourceArgumentsDescend", "JSourceArgumentsIndex",
    "JSourceArgumentsItem", "JSourceArgumentsFill", "JSourceArgumentsSweep",
    "JSourceArgumentsMap", "JSourceArgumentsIterate", "JSourceArgumentsAssemble",
    "JSourceArgumentsCreate", "JSourceArgumentsObserve", "JSourceArgumentsFactory",
    "JSourceArgumentsProgram",
)
AUDIT = "JSourceArgumentsAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "ArgObject.Layout.live", "ArgObject.Layout.vacant", "ArgObject.Layout.stored",
    "Immutable.Keeps.trans", "ArgObject.request", "ArgObject.Layout.write",
    "ArgObject.shape_eq", "ArgObject.Begin.fresh", "ArgObject.Begin.next",
    "ArgObject.Begin.output", "ArgObject.Begin.pair_eq", "ArgObject.Begin.keeps",
    "ArgObject.Begin.layout", "ArgObject.Begin.allocate", "ArgObject.measure",
    "ArgObject.size_spec", "ArgObject.Begin.length", "ArgObject.caller_ok",
    "ArgObject.callee_ok", "ArgObject.caller_word", "ArgObject.callee_word",
    "ArgObject.throw_eq", "ArgObject.denied_eq", "ArgObject.denied_fields",
    "ArgObject.Layout.protected", "ArgObject.positive", "ArgObject.recover",
    "ArgObject.Layout.finish", "ArgObject.continue_eq", "ArgObject.Layout.callee_reply",
    "ArgObject.Layout.caller_set", "ArgObject.Layout.final_state", "ArgObject.different",
    "ArgObject.locked_own", "ArgObject.lock_eq", "ArgObject.Layout.lock_reply",
    "ArgObject.index_ok", "ArgObject.successor", "ArgObject.decrement",
    "ArgObject.negative", "ArgObject.past", "ArgObject.none_left", "ArgObject.selection",
    "ArgObject.Inputs.seek", "ArgObject.end_eq", "ArgObject.no_aliases",
    "ArgObject.Inputs.stop", "ArgObject.element_ok", "ArgObject.Inputs.resume_eq",
    "ArgObject.Inputs.advance", "ArgObject.Inputs.force_resume",
    "ArgObject.Inputs.descend", "ArgObject.decimal", "ArgObject.distinct_keys",
    "ArgObject.nondigit", "ArgObject.index_key", "ArgObject.item_fields",
    "ArgObject.index_request", "ArgObject.Inputs.item", "ArgObject.at_some",
    "ArgObject.add_free", "ArgObject.unchanged", "ArgObject.filled",
    "ArgObject.sized_free", "ArgObject.Inputs.sweep", "ArgObject.visible",
    "ArgObject.Layout.present", "ArgObject.Layout.mapping", "ArgObject.Inputs.mapping_eq",
    "ArgObject.Inputs.start_eq", "ArgObject.Inputs.initial_index",
    "ArgObject.Inputs.begin_reply", "ArgObject.Inputs.map_reply",
    "ArgObject.Inputs.mapped", "ArgObject.Inputs.prepare_eq",
    "ArgObject.Inputs.prepare_reply", "ArgObject.Inputs.prepare",
    "ArgObject.Inputs.create_eq", "ArgObject.Inputs.create_reply",
    "ArgObject.Inputs.created", "ArgObject.Layout.contents", "ArgObject.Contents.edited",
    "ArgObject.Contents.get", "ArgObject.Contents.read", "ArgObject.Contents.extra",
    "ArgObject.scope_ok", "ArgObject.formal_eq", "ArgObject.inputs", "ArgObject.factory",
    "ArgObject.program", "ArgObject.initial", "ArgObject.omitted", "ArgObject.repeated",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate arguments theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing arguments theorem: " + name)
    source = "import JSourceArgumentsProgram\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching arguments theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
