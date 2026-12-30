import Test262CallableNumericMark

/-! Reject the impossible numeral through the same parser even for
a syntactically invalid input exceeding the ordinary rounding budget. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.CallableNumeric
open Values (Text Number)
open NumericText

theorem exponent_rejected (mark : Marked s) : NumericText.power s = none := by
  cases s with
  | nil => cases mark
  | cons c cs =>
    by_cases upper : c = 69
    · subst c
      cases mark with
      | tail _ seen =>
        have miss := nonempty (remains (unsigned seen) 10 0 0)
        rw [NumericText.power.eq_2]
        cases eq : sign cs with
        | mk neg t =>
          rw [eq] at miss
          simp only [miss,Bool.and_false]
          rfl
    by_cases lower : c = 101
    · subst c
      cases mark with
      | tail _ seen =>
        have miss := nonempty (remains (unsigned seen) 10 0 0)
        rw [NumericText.power.eq_3]
        cases eq : sign cs with
        | mk neg t =>
          rw [eq] at miss
          simp only [miss,Bool.and_false]
          rfl
    exact NumericText.power.eq_4 _ (fun h => by cases h)
      (fun _ eq => upper (List.cons.inj eq).1) (fun _ eq => lower (List.cons.inj eq).1)

def fraction (v : Nat) : Text → Digits
  | 46 :: xs => scan 10 v 0 xs
  | rest => ⟨v,0,rest⟩

theorem after_fraction (v : Nat) (seen : Marked t) : Marked (fraction v t).rest := by
  cases t with
  | nil => cases seen
  | cons c cs =>
    by_cases dot : c = 46
    · subst c
      cases seen with
      | tail _ h => exact remains h 10 v 0
    · rw [fraction.eq_2 _ _ (fun _ eq => dot (List.cons.inj eq).1)]
      exact seen

theorem text_eq {a b : Text} (ok : (a == b) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> cases ok; rfl
  | cons x xs ih =>
    cases b with
    | nil => cases ok
    | cons y ys =>
      change ((x == y) && (xs == ys)) = true at ok
      rw [Bool.and_eq_true] at ok
      rw [Nat.eq_of_beq_eq_true ok.1,ih ok.2]

theorem included (mark : Marked s) : s.contains 40 = true := by
  induction mark with
  | head => rw [List.contains_cons];rfl
  | tail _ _ ih =>
    rw [List.contains_cons,ih,Bool.or_true]

theorem infinity_excluded (mark : Marked s) :
    (s == [73,110,102,105,110,105,116,121]) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have same := text_eq yes
  subst s
  have no := included mark
  cases no

theorem decimal_rejected (mark : Marked s) : NumericText.decimal s = none := by
  have after := unsigned mark
  unfold NumericText.decimal
  cases eq : sign s with
  | mk neg body =>
    rw [eq] at after
    change Marked body at after
    simp only [infinity_excluded after,Bool.false_eq_true,↓reduceIte]
    let w := scan 10 0 0 body
    let t := fraction w.value w.rest
    have miss : NumericText.power t.rest = none :=
      exponent_rejected (after_fraction w.value (remains after 10 0 0))
    change (do
      guard (w.count + t.count > 0)
      let e ← NumericText.power t.rest
      let r := reduce t.value (w.count + t.count)
      return Literal.decimal neg r.1 (e - (t.count : Int) + r.2)) = none
    rw [miss]
    unfold guard
    split <;> rfl

theorem malformed (mark : Marked s) : NumericText.parse s = none := by
  cases s with
  | nil => cases mark
  | cons c cs =>
    by_cases first : c = 48
    · subst c
      cases mark with
      | tail _ more =>
        cases cs with
        | nil => cases more
        | cons x rest =>
          by_cases p0 : x = 88
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 16
          by_cases p1 : x = 120
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 16
          by_cases p2 : x = 66
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 2
          by_cases p3 : x = 98
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 2
          by_cases p4 : x = 79
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 8
          by_cases p5 : x = 111
          · subst x
            cases more with
            | tail _ found => exact radix_rejected found 8
          rw [NumericText.parse.eq_8 _ (fun eq => by cases eq)
            (fun _ eq => p0 (List.cons.inj (List.cons.inj eq).2).1)
            (fun _ eq => p1 (List.cons.inj (List.cons.inj eq).2).1)
            (fun _ eq => p2 (List.cons.inj (List.cons.inj eq).2).1)
            (fun _ eq => p3 (List.cons.inj (List.cons.inj eq).2).1)
            (fun _ eq => p4 (List.cons.inj (List.cons.inj eq).2).1)
            (fun _ eq => p5 (List.cons.inj (List.cons.inj eq).2).1)]
          exact decimal_rejected (.tail _ more)
    · rw [NumericText.parse.eq_8 _ (fun eq => by cases eq)
        (fun _ eq => first (List.cons.inj eq).1)
        (fun _ eq => first (List.cons.inj eq).1)
        (fun _ eq => first (List.cons.inj eq).1)
        (fun _ eq => first (List.cons.inj eq).1)
        (fun _ eq => first (List.cons.inj eq).1)
        (fun _ eq => first (List.cons.inj eq).1)]
      exact decimal_rejected mark

theorem nan (mark : Marked s) : evaluate (NumericText.parse (trim s)) = some .nan := by
  rw [malformed (trimmed mark)]
  rfl

def extended (s : Text) : Option Number :=
  if decide (s.length ≤ 1024) || s.contains 40 then evaluate (NumericText.parse (trim s))
  else none

theorem extension (ok : NumericText.toNumber s = some x) : extended s = some x := by
  unfold NumericText.toNumber at ok
  split at ok
  next short =>
    unfold extended
    rw [decide_eq_true short]
    exact ok
  next => cases ok

theorem parenthesis (mark : Marked s) : extended s = some .nan := by
  unfold extended
  rw [included mark,Bool.or_true]
  exact nan mark

end JsProof.Test262.CallableNumeric
