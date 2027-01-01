import FlowDataViewHook
import Test262DataViewObserve

/-!
The same heap supports named DataViews and Uint8Array aliases. Numeric
accessors and byte reads each retrieve the target's own internal slots.
Checking the typed view length comes before selecting a byte offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Objects.DataViews Flow.Linear
open Flow
open TypedArrayBrands (Store Buffer Allocation V)
open DataViewRange (State Arg Init Hook)
variable {h k : State}
variable {S A B C E : Type} {s t u : S}


def alias (name : String) (i : Nat) : Code State Access :=
  .read fun h =>
    fetch (h.target name) fun obj =>
      match TypedArrays.validate h.heap.slots h.observe (.object obj) with
      | .normal w => Linear.require (w.view.element = .uint8)
        (fetch w.length fun n => Linear.require (i < n)
          (.done ⟨⟨false,.uint8⟩,w.view.buffer,w.view.offset+i,false,none⟩))
      | _ => .blocked "invalid byte alias"

theorem alias_eq (name : String) (i : Nat) (h : State) :
    effect (alias name i) h = do
      let a ← h.byte name i
      return (a,h) := by
  rw [alias,effect,State.byte]
  cases h.target name with
  | none => rfl
  | some obj =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    cases TypedArrays.validate h.heap.slots h.observe (.object obj) with
    | normal w =>
      dsimp only
      rw [require_eq]
      cases (guard (w.view.element = .uint8) : Option Unit) with
      | none => rfl
      | some =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases w.length with
        | none => rfl
        | some n =>
          dsimp only [fetch]
          rw [require_eq]
          cases (guard (i < n) : Option Unit) <;> rfl
    | _ => rfl

def getter (name : String) (key : Getter) : Code State (Except Failure V) :=
  .read fun h =>
    fetch (h.target name) fun obj =>
      insist (DataViewTable.slots h.heap obj).isSome
        (.done (DataViews.get (DataViewTable.slots h.heap) h.observe (.object obj) key))

theorem getter_eq (name : String) (key : Getter) (h : State) :
    effect (getter name key) h = do
      let answer ← h.metadata name key
      return (answer,h) := by
  rw [getter,effect,State.metadata]
  cases h.target name with
  | none => rfl
  | some obj =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    rw [Linear.test]
    cases (guard (DataViewTable.slots h.heap obj).isSome : Option Unit) <;> rfl

end JsProof.Test262.DataViewFlow
