import JModelAsyncMachine
import ObjectRules

/-!
A normal value that must survive every possible getter implementation
can be checked by routing getters to one rejecting dispatcher. This
also covers inherited properties and the absent-property result.
A successful read leaves both the heap and its enclosing state intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorData
open Objects Flow.Linear AsyncMachine

variable {S W : Type} {h : Heap S} {i : ObjectId} {k : Key} {v : Objects.Value}
  {depth : Nat} {s t : W}

def reject : Calls S := fun _ _ _ h => (.typeError,h)

def load (h : Heap S) (i : ObjectId) (k : Key) (depth : Nat) : Option Objects.Value := do
  let (.normal value,_) ← Objects.get reject h i k (.object i) depth | none
  return value

theorem getter_independent : load h i k depth = some v ↔
    ∀ call, Get call h i k (.object i) depth (.normal v,h) := by
  constructor
  · intro ok call
    unfold load Objects.get at ok
    cases hit : search h i k depth with
    | none => rw [hit] at ok; cases ok
    | some d =>
      refine ⟨d,search_iff.mpr hit,?_⟩
      rw [hit,Option.map_some] at ok
      cases seen : d.map Found.descriptor with
      | none => rw [seen] at ok; cases ok; exact .absent
      | some desc =>
        rw [seen] at ok
        cases desc with
        | data => cases ok; exact .data
        | accessor getter => cases getter <;> cases ok; exact .missing
  · intro ok
    rw [load,get_iff.mp (ok reject)]
    rfl

def read (store : W → Heap S) (i : ObjectId) (k : Key) (depth : Nat) : Code W Objects.Value :=
  AsyncMachine.observe fun s => load (store s) i k depth

theorem read_iff {store : W → Heap S} :
    Ends (read store i k depth) s v t ↔
      (∀ call, Get call (store s) i k (.object i) depth (.normal v,store s)) ∧ s = t := by
  rw [read,observe_iff,getter_independent]

end JsProof.JSCert.Registered.GeneratorData
