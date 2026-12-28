import Test262RegExpBirthFlags

/-! Distinct evaluations remain distinct after both Script assignments.
The result follows from the fresh allocations even when the literal
texts coincide. Explicit same-value queries test the opposite answer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBirth
open Objects
open RegExpMatch (Lookup resolve Resolved resolved)
open StringFlags (Realm)

def references (a b : Binding) (v w : Frame) :=
  [lookup a.name v.id,lookup b.name w.id]

def pair (r : Realm) (a b : Binding) (same : Bool) : Option Realm := do
  let x ← declare r a.name
  let y ← declare x b.name
  let v ← create y a
  let w ← create v.realm b
  if resolve w.realm.heap (references a b v w) && decide (decide (v.id = w.id) = same)
  then some w.realm else none

def Compared (r : Realm) (a b : Binding) (same : Bool) (t : Realm) :=
  ∃ x y v w, Declared r a.name x ∧ Declared x b.name y ∧
    Created y a v ∧ Created v.realm b w ∧ w.realm = t ∧
    Resolved t.heap (references a b v w) ∧
    t.heap.node v.id = some StringFlags.literal ∧
    t.heap.node w.id = some StringFlags.literal ∧
    v.id ≠ w.id ∧ same = false

theorem compared (ok : pair r a b same = some t) : Compared r a b same t := by
  obtain ⟨x,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,two,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next good =>
    cases done
    have left := created one
    have right := created two
    have diff := left.separate right
    obtain ⟨look,value⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨x,y,v,w,declared first,declared second,left,right,rfl,resolved look,
      left.preserves right,right.target,diff,(of_decide_eq_true value).symm.trans
        (decide_eq_false diff)⟩
  next => cases done

theorem no_alias (r : Realm) (a b : Binding) : pair r a b true = none := by
  cases eq : pair r a b true with
  | none => rfl
  | some t =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bad⟩ := compared eq
    cases bad

end JsProof.Test262.RegExpBirth
