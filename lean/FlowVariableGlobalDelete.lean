import FlowVariableGlobalCompare

/-!
Deletion returns the actual updated object even if the subsequent
test will reject it. The non-configurable data property preserves
the same state for all four deletion observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableGlobalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap)
open Values (Text)
open GeneratorMeta (V key ascii num flag)
open FunctionResolutionComposition (fill fill_eq self self_eq write write_eq read_eq erase erase_eq)
open VariableGlobal (Reference Mode world global literal cursor marker attributes)
variable {p : VariableGlobal.Program} {mode : Mode} {g t : Object} {x : String}
  {h u : Heap Unit} {v : V} {name prop : Text}

def remove (r : Reference) : Code Object Bool := .read fun g =>
  (isolate (world g) (erase r)).bind fun result =>
    match result.1 with
    | .normal answer => fetch (result.2.node 0) fun t => .write t (.done answer)
    | _ => .blocked "abrupt delete"

theorem remove_eq {r} (denied : VariableGlobal.erase g r = some (.normal false,world g)) :
    effect (remove r) g = some (false,g) := by
  rw [remove,effect,sequence,isolate_eq,erase_eq,denied]
  rfl

def denied (x : String) (bitOr : Bool) : Code Object Unit :=
  (remove (.name x)).bind fun left =>
    if bitOr then
      (remove (field x)).bind fun right => insist (!(left || right)) (.done ())
    else
      insist (!left) <| (remove (field x)).bind fun right => insist (!right) (.done ())

theorem denied_eq (bitOr : Bool) (ok : VariableGlobal.Denied x g) :
    store (denied x bitOr) g = some g := by
  have decision : effect (remove (field x)) g = some (false,g) := remove_eq ok.2
  rw [denied,store_bind,remove_eq ok.1]
  cases bitOr
  · change store ((remove (field x)).bind fun right => insist (!right) (.done ())) g = _
    rw [store_bind,decision]; rfl
  · change store ((remove (field x)).bind fun right => insist (!(false || right)) (.done ())) g = _
    rw [store_bind,decision]; rfl

theorem nonconfigurable {b : Bool}
    (hit : g.own (key x) = some (.data v true true false)) : Trace (denied x b) g () g :=
  store_trace.mpr (denied_eq b (VariableGlobal.nonconfigurable hit))

theorem both_evaluated {b : Bool} (ok : VariableGlobal.Denied x g)
    (ran : Trace (denied x b) g () t) :
    Trace (remove (.name x)) g false g ∧ Trace (remove (field x)) g false t := by
  have eq : g = t := Option.some.inj ((denied_eq b ok).symm.trans (store_trace.mp ran))
  subst t
  exact ⟨trace_iff.mpr (remove_eq ok.1),trace_iff.mpr (remove_eq ok.2)⟩

end JsProof.Test262.VariableGlobalComposition
