import FlowVariableGlobalDelete

/-!
Declare before attempting either a read or a deletion. The bare
declaration at the end of the alias Script must not reset the data
property. A duplicate reservation preserves its original attributes.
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

open VariableGlobal (descriptor descriptor_after writes)

theorem filled (x) : store (fill false [key x]) {} = some (global x) :=
  fill_eq ..

theorem twice (x) : store (fill false [key x,key x]) {} = some (global x) :=
  (fill_eq ..).trans (congrArg some (VariableGlobal.duplicate x))

theorem putName (x actual) :
    store (write (.name x) actual) (global x) = some (VariableGlobal.store x actual) :=
  (write_eq ..).trans (writes x actual)

theorem putField (x actual) :
    store (write (field x) actual) (global x) = some (VariableGlobal.store x actual) :=
  putName ..

def useField (x : String) (v prop name : Text) : Code Object Unit :=
  (fill false [key x]).bind fun _ =>
    (write (field x) (literal v)).bind fun _ =>
      (paired x prop name).bind fun _ =>
        (VariableHoistComposition.layout (.bare (key x))).bind fun _ => .done ()

theorem field_result (x v prop name) :
    store (useField x v prop name) {} =
      if VariableGlobal.agrees v prop name then some (VariableGlobal.store x (literal v)) else none := by
  rw [useField,store_prefix (filled x),store_prefix (putField ..),store_then,paired_eq]
  cases VariableGlobal.agrees v prop name <;> rfl

def useDelete (x : String) (v name prop : Text) : Code Object Unit :=
  (fill false [key x,key x]).bind fun _ =>
    (denied x false).bind fun _ =>
      (write (.name x) (literal v)).bind fun _ =>
        (denied x true).bind fun _ => bitwise x name prop

theorem delete_result (x v name prop) :
    store (useDelete x v name prop) {} =
      if VariableGlobal.agrees v prop name then some (VariableGlobal.store x (literal v)) else none := by
  rw [useDelete,store_prefix (twice x),
    store_prefix (denied_eq false (VariableGlobal.nonconfigurable (descriptor x))),
    store_prefix (putName ..),
    store_prefix (denied_eq true (VariableGlobal.nonconfigurable (descriptor_after ..))),
    bitwise_eq]

def numeric (x : String) (v expected : Nat) : Code Object Unit :=
  (fill false [key x]).bind fun _ =>
    (self (key x)).bind fun
    | .normal (some (.primitive .undef)) =>
      (write (.name x) (num v)).bind fun _ =>
        (compareAt (.name x) (num expected)).bind fun ok => insist ok (.done ())
    | _ => .blocked "self assignment failed"

theorem numeric_result (x v expected) :
    store (numeric x v expected) {} =
      if GeneratorMeta.strict (num v) (num expected) then some (VariableGlobal.store x (num v))
      else none := by
  have copied := (self_eq _ _).trans (VariableHoist.self_bound (descriptor x))
  rw [numeric,store_prefix (filled x),store_continue copied]
  dsimp only [Objects.Value.undef]
  rw [store_prefix (putName ..),store_bind,(field_eq ..).2]
  cases GeneratorMeta.strict (num v) (num expected) <;> rfl

end JsProof.Test262.VariableGlobalComposition
