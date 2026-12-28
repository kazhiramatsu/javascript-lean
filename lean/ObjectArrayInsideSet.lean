import ObjectArrayWrite

/-!
An indexed Set below the receiver's current length. Consult the whole
prototype chain before invoking the Array exotic data-property update.
Even a hole may resolve to an inherited setter. For an in-range write
with the original receiver the ordinary execution agrees with this
projection, including every effect of invoking an accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Inside
open Values

variable {S : Type}

def data (h : Heap S) (i : ObjectId) (o : Object) (n : Nat) (w : Bool) (k : Key) (v : Value) :
    Outcome S Bool :=
  match writeElement o n w k v with
  | (true,after) => (.normal true,h.setNode i after)
  | (false,_) => (.normal false,h)

def dispatch (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object)
    (n : Nat) (w : Bool) (k : Key) (v : Value) : Option Descriptor → Outcome S Bool
  | none | some (.data _ true ..) => data h i o n w k v
  | some (.data _ false ..) | some (.accessor _ none ..) => (.normal false,h)
  | some (.accessor _ (some f) ..) => Outcome.map (fun _ => true) (call f (.object i) [v] h)

def perform (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object)
    (n : Nat) (w : Bool) (k : Key) (v : Value) (fuel : Nat) : Option (Outcome S Bool) :=
  (search h i k fuel).map fun hit => dispatch call h i o n w k v (hit.map Found.descriptor)

variable {n j fuel : Nat} {k : Key} {h : Heap S} {i : ObjectId} {o : Object}

theorem below (index : k.arrayIndex = some j) (lt : j < n) : eligible n k = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨_,hit,ge⟩ := eligible_iff.mp e
  rw [index] at hit
  cases hit
  exact Nat.not_le_of_lt lt ge

theorem unchanged_length (node : h.node i = some o) (index : k.arrayIndex = some j)
    (lt : j < n) (w : Bool) (v : Value) :
    writeData h k v (.object i) = some (data h i o n w k v) := by
  rw [writeData,node,data,writeElement,below index lt]
  dsimp only
  cases o.replacement k v <;> rfl

theorem same_dispatch (node : h.node i = some o) (index : k.arrayIndex = some j)
    (lt : j < n) (w : Bool) (v : Value) (call : Calls S) (d : Option Descriptor) :
    writeDescriptor call h k v (.object i) d = some (dispatch call h i o n w k v d) := by
  cases d with
  | none => exact unchanged_length node index lt w v
  | some desc =>
    cases desc with
    | data old flag e c =>
      cases flag with
      | false => rfl
      | true => exact unchanged_length node index lt w v
    | accessor _ setter _ _ => cases setter <;> rfl

theorem ordinary (node : h.node i = some o) (index : k.arrayIndex = some j)
    (lt : j < n) (w : Bool) (v : Value) (call : Calls S) (fuel : Nat) :
    set call h i k v (.object i) fuel = perform call h i o n w k v fuel := by
  rw [set,perform]
  cases found : search h i k fuel with
  | none => rfl
  | some d => exact same_dispatch node index lt w v call _

theorem setter {f owner g e c} (v : Value) (call : Calls S)
    (hit : search h i k fuel = some (some ⟨owner,.accessor g (some f) e c⟩)) (w : Bool) :
    perform call h i o n w k v fuel =
      some (Outcome.map (fun _ => true) (call f (.object i) [v] h)) := by
  rw [perform,hit]
  rfl

end JsProof.Objects.Arrays.Inside
