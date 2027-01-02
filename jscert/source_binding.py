"""Audit strict binding instantiation and exact function frame effects."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceBindingLayout", "JSourceBindingArguments", "JSourceBindingFunctions",
    "JSourceBindingFormals", "JSourceBindingLaunch", "JSourceBindingFrame",
    "JSourceBindingActivation", "JSourceBindingCreate", "JSourceBindingTree",
    "JSourceBindingDecl", "JSourceBindingMethod", "JSourceBindingSeed",
    "JSourceBindingSlots", "JSourceBindingBody", "JSourceBindingRun",
    "JSourceBindingWrites", "JSourceBindingFresh", "JSourceBindingFootprint",
    "JSourceBindingProgram", "JSourceBindingLinked", "JSourceBindingResident",
    "JSourceBindingPlace", "JSourceBindingStart", "JSourceBindingInitial",
)
AUDIT = "JSourceBindingAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Binding.function_ct", "Binding.ct_ok", "Binding.no_ok", "Binding.present_ok",
    "Binding.present_view", "Binding.names_ok", "Binding.slot_label",
    "Binding.read_formals", "Binding.Phases.selected", "Binding.Phases.last",
    "Binding.Phases.afterArguments", "Binding.read_cast", "Binding.Phases.create",
    "Binding.Phases.found", "Binding.Phases.afterFunctions", "Binding.Phases.functions",
    "Binding.Phases.afterFormals", "Binding.Phases.invoke_eq", "Binding.Phases.formals",
    "Binding.Phases.force", "Binding.Phases.run", "Binding.Phases.response",
    "Binding.Phases.exact", "Binding.Phases.unique", "Binding.chain_typed",
    "Binding.variables_chain", "Binding.Frame.head", "Binding.Frame.cell",
    "Binding.Frame.growth", "Binding.Frame.probe", "Binding.Activation.contents",
    "Binding.Activation.lookup", "Binding.Activation.creation",
    "Binding.Activation.exact", "Binding.Activation.environments",
    "Binding.Frame.activate", "Binding.Frame.exact", "Binding.statement_eq",
    "Binding.statement_ok", "Binding.ret_ok", "Binding.body_ok", "Binding.body_eq",
    "Binding.block_eq", "Binding.block_ok", "Binding.element_ok", "Binding.code_eq",
    "Binding.code_ok", "Binding.reset_eq", "Binding.statement_vars",
    "Binding.return_vars", "Binding.body_vars", "Binding.code_vars",
    "Binding.declarations", "Binding.statement_labels", "Binding.body_labels",
    "Binding.code_labels", "Binding.OptionalSlot.update", "Binding.OptionalSlot.updates",
    "Binding.keyed_batch", "Binding.OptionalSlot.preserve", "Binding.formals_key",
    "Binding.scope_key", "Binding.code_key", "Binding.call_key", "Binding.base_eq",
    "Binding.base_ok", "Binding.getter_eq", "Binding.getter_ok", "Binding.wrapped",
    "Binding.callable_eq", "Binding.callable_ok", "Binding.call_value", "Binding.seed_eq",
    "Binding.seed_slots", "Binding.Slots.modified", "Binding.Slots.transfer",
    "Binding.read_method", "Binding.Slots.read_scope", "Binding.Slots.read_body",
    "Binding.Slots.read_call", "Binding.function_ok", "Binding.program_eq",
    "Binding.strict", "Binding.not_empty", "Binding.function_slots",
    "Binding.function_entry", "Binding.Activation.complete", "Binding.Complete.plan",
    "Binding.Complete.exec", "Binding.Complete.program", "Binding.Complete.statement",
    "Binding.Complete.observe", "Binding.Complete.flow", "Binding.Writes.refl",
    "Binding.Writes.trans", "Binding.Writes.next", "Binding.writes",
    "Binding.restrict_access", "Binding.write_length", "Binding.writes_indices",
    "Binding.fresh_pair", "Binding.fresh_create", "Binding.response_state",
    "Binding.creation_frame", "Binding.Activation.first_write",
    "Binding.Activation.fresh", "Binding.Activation.footprint",
    "Binding.Activation.elsewhere", "Binding.Activation.preserve",
    "Binding.Activation.other_record", "Binding.Activation.result",
    "Binding.Session.contract", "Binding.Session.agrees", "Binding.Session.force",
    "Binding.program", "Binding.concrete", "Binding.linked_command",
    "Binding.linked_body", "Binding.linked_code", "Binding.linked_function",
    "Binding.linked_scope", "Binding.Internal.empty", "Binding.Internal.install",
    "Binding.Internal.batch", "Binding.Internal.methods", "Binding.resident",
    "Binding.Internal.closed", "Binding.fresh_function", "Binding.allocate_pair",
    "Binding.place", "Binding.Placed.state_ok", "Binding.Placed.growth",
    "Binding.Placed.next", "Binding.Placed.slots", "Binding.Placed.allocated",
    "Binding.source_text", "Binding.origin_ok", "Binding.caller_ctx", "Binding.caller_eq",
    "Binding.caller_chain", "Binding.caller_strict", "Binding.caller_thrower",
    "Binding.opened", "Binding.opened_frame", "Binding.opened_slots",
    "Binding.opened_counter", "Binding.placement", "Binding.initial",
    "Binding.Session.changed", "Binding.omitted", "Binding.repeated",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate binding theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing binding theorem: " + name)
    source = "import JSourceBindingInitial\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching binding theorem audit")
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
