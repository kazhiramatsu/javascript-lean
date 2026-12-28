import Test262EntryFailureCall

/-! In addition to the script assertions, prove the return call count
from the observed phase. A throwing return callback can otherwise be
invisible because IteratorClose preserves the pending exception. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open Objects
open Keyed.Constructor (Origin End)

def count : Origin → Option Nat
  | .advance | .done | .value => some 0
  | .notPair | .first | .second | .add => some 1
  | _ => none

def thrown (c : Code) (h : Store) : Objects.Completion Objects.Value → Option Expected
  | .typeError => some .typeError
  | .throwValue (.object i) => do
    let (.normal (.object ctor),_) ← get (invoke c) h i constructorKey (.object i) h.nodes.length
      | none
    guard (decide (ctor = custom))
    return .custom
  | _ => none

def Caught (c : Code) (h : Store) (result : Objects.Completion Objects.Value) :
    Expected → Prop
  | .typeError => result = .typeError
  | .custom => ∃ i t, result = .throwValue (.object i) ∧
    Get (invoke c) h i constructorKey (.object i) h.nodes.length (.normal (.object custom),t)

theorem recognized {c h result expected} (ok : thrown c h result = some expected) :
    Caught c h result expected := by
  cases result with
  | normal _ => cases ok
  | typeError => cases ok; rfl
  | throwValue e =>
    cases e with
    | symbol _ | primitive _ => cases ok
    | object i =>
      rw [thrown] at ok
      obtain ⟨⟨result,t⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | typeError | throwValue _ => cases more
      | normal v =>
        cases v with
        | symbol _ | primitive _ => cases more
        | object ctor =>
          obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp more
          rw [of_decide_eq_true same] at hit
          cases done
          exact ⟨i,t,rfl,get_iff.mpr hit⟩

def signature (c : Code) :=
  match c.api with
  | none => true
  | some name => decide (methodType start = some name)

def flag (c : Code) (h : Store) :=
  match c.observed with
  | none => true
  | some yes => decide (h.extra.returned = yes)

def valid (c : Code) (out : End State) :=
  !out.heap.extra.unsupported &&
    decide (thrown c out.heap out.result = some c.expected) &&
    decide (count out.phase = some out.heap.extra.calls) && flag c out.heap

def Verified (c : Code) :=
  signature c = true ∧ ∃ out,
    FromEntries.Applied (policy c) start sourceId out ∧
    out.heap.extra.unsupported = false ∧ Caught c out.heap out.result c.expected ∧
    count out.phase = some out.heap.extra.calls ∧ flag c out.heap = true

def accepted (c : Code) : Bool := Id.run do
  if !signature c then return false
  let some out := FromEntries.run (policy c) 14 start sourceId | return false
  return valid c out

theorem accepted_sound (ok : accepted c = true) : Verified c := by
  unfold accepted at ok
  cases api : signature c with
  | false => rw [api] at ok; cases ok
  | true =>
    rw [api] at ok
    cases ran : FromEntries.run (policy c) 14 start sourceId with
    | none => rw [ran] at ok; cases ok
    | some out =>
      rw [ran] at ok
      change valid c out = true at ok
      simp only [valid,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
      exact ⟨api,out,FromEntries.sound ran,ok.1.1.1,recognized ok.1.1.2,ok.1.2,ok.2⟩

theorem call_count (ok : Verified c)
    (actual : FromEntries.Applied (policy c) start sourceId out) :
    count out.phase = some out.heap.extra.calls := by
  obtain ⟨_,_,ran,_,_,counted,_⟩ := ok
  cases ran.unique actual
  exact counted

end JsProof.Test262.EntryFailure
