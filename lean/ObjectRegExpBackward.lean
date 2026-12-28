import ObjectRegExpBackreference

/-! ECMA-262 (2025) §§22.2.2.4, 22.2.2.7.2–3. Reuse an ordinary
UTF-16 matcher on a reversed prefix for backward matching. Only
the captures leave the assertion. The reversed position never
becomes the next position in the outer search. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBehind
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward)
open RegExpContext (consume Consumed canonical peek reset)

def start (s : Text) (x : Cursor) : Cursor := ⟨0,(s.take x.index).reverse,x.captures⟩

def assertion (s : Text) (b : Bool) (m : Matcher) : Matcher :=
  peek b (fun x k => m (start s x) k)

variable {s : Text} {m : Matcher} {x y z : Cursor} {k : Continue} {fold : Bool} {n : Nat}

theorem forward (s : Text) (b : Bool) (m : Matcher) : Forward (assertion s b m) :=
  RegExpContext.peek_forward _ _

theorem committed (hit : m (start s x) some = some y) (k : Continue) :
    assertion s true m x k = k (reset x y) ∧ assertion s false m x k = none := by
  dsimp only [assertion,peek]
  rw [hit]
  exact ⟨rfl,rfl⟩

theorem atomic (hit : m (start s x) some = some y) (failed : k (reset x y) = none) :
    assertion s true m x k = none := (committed hit k).1.trans failed

theorem missed (miss : m (start s x) some = none) (k : Continue) :
    assertion s true m x k = none ∧ assertion s false m x k = k x := by
  dsimp only [assertion,peek]
  rw [miss]
  exact ⟨rfl,rfl⟩

def reflected (fold : Bool) (n : Nat) : Matcher := fun x k => do
  let y ← consume fold ((x.slot n).getD []).reverse x
  k y

theorem reflected_iff :
    reflected fold n x k = some z ↔
      ∃ y, Consumed fold ((x.slot n).getD []).reverse x y ∧ k y = some z := by
  change (consume fold ((x.slot n).getD []).reverse x).bind k = some z ↔ _
  rw [Assign.bind_some_iff]
  constructor
  · rintro ⟨v,ok,done⟩;exact ⟨v,RegExpContext.consume_iff.mp ok,done⟩
  · rintro ⟨v,ok,done⟩;exact ⟨v,RegExpContext.consume_iff.mpr ok,done⟩

theorem reflected_suffix (hit : reflected fold n (start s x) some = some y) :
    ∃ actual, s.take x.index = y.rest.reverse ++ actual ∧
      actual.map (canonical fold) = ((x.slot n).getD []).map (canonical fold) ∧
      y.captures = x.captures ∧ y.index = ((x.slot n).getD []).length := by
  obtain ⟨a,read,eq⟩ := reflected_iff.mp hit
  cases eq
  obtain ⟨used,rest,letters⟩ := read.spelling
  obtain ⟨_,endPos,slots⟩ := read.effects
  refine ⟨used.reverse,?_,?_,slots,?_⟩
  · change (s.take x.index).reverse = _ at rest
    have rev := congrArg List.reverse rest
    rw [List.reverse_reverse,List.reverse_append] at rev
    exact rev
  · rw [List.map_reverse,letters,List.map_reverse,List.reverse_reverse];rfl
  · rw [endPos,List.length_reverse];exact Nat.zero_add _

theorem no_past_start (short : x.index < ((x.slot n).getD []).length) (s : Text)
    (fold : Bool) : reflected fold n (start s x) some = none := by
  cases tried : reflected fold n (start s x) some with
  | none => rfl
  | some a =>
    obtain ⟨y,read,_⟩ := reflected_iff.mp tried
    have bound := read.effects.1.bounded.2
    rw [read.effects.2.1,List.length_reverse,Nat.add_assoc] at bound
    have size := Nat.le_of_add_right_le (Nat.le_of_eq (Nat.add_left_cancel bound))
    change ((x.slot n).getD []).length ≤ (s.take x.index).reverse.length at size
    rw [List.length_reverse,List.length_take] at size
    exact False.elim (Nat.not_le_of_gt short (Nat.le_trans size (Nat.min_le_left _ _)))

theorem sliced (short : x.index < ((x.slot n).getD []).length) (s : Text)
    (fold : Bool) (k : Continue) :
    assertion s true (reflected fold n) x k = none ∧
      assertion s false (reflected fold n) x k = k x :=
  missed (m := reflected fold n) (x := x) (s := s) (no_past_start short s fold) k

end JsProof.Objects.RegExpBehind
