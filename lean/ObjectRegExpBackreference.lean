import ObjectRegExpLookahead

/-! ECMA-262 (2025) §§22.2.2.7.2–3. A forward numbered
backreference checks the current capture against the remaining
UTF-16 units. An unmatched capture acts as an empty reference.
The caller restricts case-insensitive inputs and classes to ASCII. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before)

def canonical (fold : Bool) (c : Nat) :=
  if fold && decide (97 ≤ c ∧ c ≤ 122) then c-32 else c

def consume (fold : Bool) : Text → Cursor → Option Cursor
  | [],x => some x
  | c :: cs,x =>
    match x.rest with
    | [] => none
    | u :: tail =>
      if canonical fold c = canonical fold u then consume fold cs (x.advance tail) else none

inductive Consumed (fold : Bool) : Text → Cursor → Cursor → Prop where
  | nil : Consumed fold [] x x
  | next : x.rest = u :: tail → canonical fold c = canonical fold u →
      Consumed fold cs (x.advance tail) y → Consumed fold (c :: cs) x y

variable {fold : Bool} {cs : Text} {x y : Cursor} {n : Nat}

theorem consume_iff : consume fold cs x = some y ↔ Consumed fold cs x y := by
  constructor
  · intro ok
    induction cs generalizing x with
    | nil => cases ok;exact .nil
    | cons c cs ih =>
      rw [consume] at ok
      split at ok
      next => cases ok
      next head =>
        split at ok
        next eq => exact .next head eq (ih ok)
        next => cases ok
  · intro ok
    induction ok with
    | nil => rfl
    | next head same _ ih => rw [consume,head];dsimp only;rw [ite_eq_left same];exact ih

theorem Consumed.effects (ok : Consumed fold cs x y) :
    Before x y ∧ y.index = x.index + cs.length ∧ y.captures = x.captures := by
  induction ok with
  | nil => exact ⟨.refl _,rfl,rfl⟩
  | next head _ _ ih =>
    obtain ⟨before,final,captures⟩ := ih
    refine ⟨(RegExpCore.one_unit head).trans before,?_,captures⟩
    rw [final,List.length_cons,Cursor.advance,Nat.succ_add];rfl

theorem Consumed.spelling (ok : Consumed fold cs x y) :
    ∃ actual, x.rest = actual ++ y.rest ∧
      actual.map (canonical fold) = cs.map (canonical fold) := by
  induction ok with
  | nil => exact ⟨[],rfl,rfl⟩
  | @next u _ _ _ _ _ head same _ ih =>
    obtain ⟨us,rest,eq⟩ := ih
    refine ⟨u :: us,?_,?_⟩
    · rw [head,List.cons_append];exact congrArg (List.cons u) rest
    · rw [List.map_cons,List.map_cons,same,eq]

def reference (fold : Bool) (n : Nat) : Matcher := fun x k => do
  let y ← consume fold ((x.slot n).getD []) x
  k y

theorem unset (notYet : x.slot n = none) (fold : Bool) (k : Continue) :
    reference fold n x k = k x := by rw [reference,notYet];rfl

theorem reference_iff :
    reference fold n x k = some z ↔
      ∃ y, Consumed fold ((x.slot n).getD []) x y ∧ k y = some z := by
  change (consume fold ((x.slot n).getD []) x).bind k = some z ↔ _
  rw [Assign.bind_some_iff]
  constructor
  · rintro ⟨w,ok,yes⟩;exact ⟨w,consume_iff.mp ok,yes⟩
  · rintro ⟨w,ok,yes⟩;exact ⟨w,consume_iff.mpr ok,yes⟩

theorem ref_forward (fold : Bool) (n : Nat) : Forward (reference fold n) := by
  constructor
  · intro x k z ok
    obtain ⟨w,part,final⟩ := reference_iff.mp ok
    exact ⟨w,part.effects.1,final⟩
  · intro x k t same
    rw [reference,reference]
    cases hit : consume fold ((x.slot n).getD []) x with
    | none => rfl
    | some y => exact same y (consume_iff.mp hit).effects.1

end JsProof.Objects.RegExpContext
