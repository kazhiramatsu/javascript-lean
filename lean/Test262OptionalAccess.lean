import ObjectAccess
import Test262ObjectValues

/-!
ECMA-262 (2025) §13.3.9. Read an ordinary optional property,
possibly followed by an optional computed property. The latter sees
the post-getter heap if and only if the first result is an object
in the admitted domain. A missing model for primitive boxing gives
none, distinct from an exception and from undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Optional
open Objects (Heap Outcome Calls Key)

abbrev Index (S : Type) := Heap S → Option (Outcome S Key)

variable {S : Type}

def constant (k : Key) : Index S := fun h => some (.normal k,h)

def get (call : Calls S) (h : Heap S) (v : Objects.Value) (index : Index S) (fuel : Nat) :
    Option (Outcome S Objects.Value) :=
  match v with
  | .primitive .undef | .primitive .null => some (.normal .undef,h)
  | .object id => do
    let (out,t) ← index h
    match out with
    | .normal k => Objects.get call t id k v fuel
    | .typeError => some (.typeError,t)
    | .throwValue reason => some (.throwValue reason,t)
  | _ => none

def field (call : Calls S) (h : Heap S) (v : Objects.Value) (k : Key) (fuel : Nat) :=
  get call h v (constant k) fuel

def nested (call : Calls S) (h : Heap S) (v : Objects.Value) (k : Key) (index : Index S)
    (fuel : Nat) : Option (Outcome S Objects.Value) := do
  let first ← field call h v k fuel
  first.bind fun x t => get call t x index fuel

theorem skipped (call : Calls S) (h : Heap S) (index : Index S) (fuel : Nat) :
    get call h .undef index fuel = some (.normal .undef,h) ∧
    get call h (.primitive .null) index fuel = some (.normal .undef,h) := ⟨rfl,rfl⟩

theorem receiver (call : Calls S) (h : Heap S) (id : Nat) (k : Key) (fuel : Nat) :
    field call h (.object id) k fuel = Objects.get call h id k (.object id) fuel := rfl

theorem index_after {call : Calls S} {h t u : Heap S} {v k id index key fuel}
    (first : field call h v k fuel = some (.normal (.object id),t))
    (keyEval : index t = some (Objects.Completion.normal key,u)) :
    nested call h v k index fuel = Objects.get call u id key (.object id) fuel := by
  rw [nested,first]
  change get call t (.object id) index fuel = _
  rw [get,keyEval]
  rfl

theorem skipped_after {call : Calls S} {h t : Heap S} {v k fuel}
    (first : field call h v k fuel = some (.normal .undef,t)) (index : Index S) :
    nested call h v k index fuel = some (.normal .undef,t) := by
  rw [nested,first]
  rfl

theorem thrown_after {call : Calls S} {h t : Heap S} {v k fuel reason}
    (first : field call h v k fuel = some (.throwValue reason,t)) (index : Index S) :
    nested call h v k index fuel = some (.throwValue reason,t) := by
  rw [nested,first]
  rfl

end JsProof.Test262.Optional
