import ObjectRegExpOptionalAlphabet

/-! Repeated occurrences in the subject do not change the outcome.
All alternatives that accept the same code point invoke exactly the
same continuation, including when it fails and causes a retry. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Objects.RegExpOptionalClass
open Values (Text)
open EscapedClasses renaming Kind → Shorthand
open RegExpTracks (State Matcher Continuation Reply choose)
open RegExpMeasured (Term compile)

def choices : List Nat → Term
  | [] => .atom (.literal 0)
  | c :: cs => .alt (.atom (.literal c)) (choices cs)

def test (s : Text) (u : Bool) (f : Nat → Bool) : Matcher := fun x k =>
  match point s u x.index with
  | none => some none
  | some c => if f c then RegExpTracks.advance s (Text.encode c) x k else some none

theorem merge (a b : Bool) (out : Reply) :
    (match if a then out else some none with
    | some none => if b then out else some none
    | other => other) = if a || b then out else some none := by
  cases a <;> cases b <;> cases out with
  | none => rfl
  | some z => cases z <;> rfl

theorem member (v c : Nat) (cs : List Nat) :
    accepts v (c::cs) = (decide (v = c) || accepts v cs) := by
  rw [accepts]
  by_cases h : v = c
  · rw [ite_eq_left h,decide_eq_true h];rfl
  · rw [ite_eq_right h,decide_eq_false h];rfl

theorem combined (s : Text) (u : Bool) (c : Nat) (cs : List Nat) (x : State)
    (k : Continuation) :
    choose (RegExpMeasured.advance s u (.literal c)) (test s u (fun v => accepts v cs)) x k =
      test s u (fun v => accepts v (c::cs)) x k := by
  unfold choose test RegExpMeasured.advance point
  cases read : (if u then s.codePointAt x.index else s.unitAt x.index) with
  | none => rfl
  | some v =>
    dsimp only
    let a := RegExpTracks.advance s (Text.encode v) x k
    exact (merge (decide (v = c)) (accepts v cs) a).trans
      (congrArg (fun hit : Bool => if hit then a else some none) (member v c cs).symm)

theorem compiled (s : Text) (u : Bool) (ns : RegExpNames.Names) (i : Nat)
    (cs : List Nat) (x : State) (k : Continuation) :
    compile s u ns i (choices cs) x k = test s u (fun n => accepts n cs) x k := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [choices,compile,compile,← combined]
    unfold choose
    rw [ih]

def negative (kind : Shorthand) (s : Text) (u : Bool) :=
  choices (symbols kind s u s.length)

theorem literal_equivalent (kind : Shorthand) (s : Text) (u : Bool) (ns : RegExpNames.Names)
    (i : Nat) (x : State) (k : Continuation) :
    compile s u ns i (negative kind s u) x k = test s u (fun c => !kind.test c) x k := by
  rw [negative,compiled]
  unfold test
  cases hit : point s u x.index with
  | none => rfl
  | some c =>
    dsimp only
    simp only [exact_at kind hit]

def optional (kind : Shorthand) (s : Text) (u : Bool) : Term :=
  .alt (.capture none (negative kind s u)) .empty

theorem choices_empty (cs : List Nat) : (choices cs).names = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ([] : RegExpNames.Names) ++ (choices cs).names = []
    rw [ih];rfl

theorem optional_names (kind : Shorthand) (s : Text) (u : Bool) :
    (optional kind s u).names = [none] := by
  change (none :: (choices (symbols kind s u s.length)).names) ++ [] = _
  rw [choices_empty];rfl

theorem greedy (kind : Shorthand) (s : Text) (u : Bool) (ns : RegExpNames.Names)
    (i : Nat) (x : State) (k : Continuation) :
    compile s u ns i (optional kind s u) x k =
      match test s u (fun c => !kind.test c) x (fun y => k (x.store i y)) with
      | some none => k x
      | other => other := by
  rw [optional,compile,compile,compile,choose,literal_equivalent]
  cases test s u (fun c => !kind.test c) x (fun y => k (x.store i y)) with
  | none => rfl
  | some z => cases z <;> rfl

end JsProof.Objects.RegExpOptionalClass
