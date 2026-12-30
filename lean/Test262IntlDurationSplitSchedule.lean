import Test262IntlDurationSplitLead

/-!
Loop indices are projected to their actual remaining slices. The
first index selects the leading unit. Each later index starts a fresh
scan to the end, including runs that skip intermediate units entirely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open Intl.Duration
open IntlDurationTime (Period periods)

def tails : List Period → List (List Period)
  | [] => []
  | k::ks => (k::ks)::tails ks

structure Trial where
  largest : Period
  fromSmaller : List Period

def rows (k : Period) (ks : List Period) := (tails ks).map (Trial.mk k)

def schedule : List Period → List Trial
  | [] => []
  | k::ks => rows k ks ++ schedule ks

theorem tails_length (ks : List Period) : (tails ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg Nat.succ ih

theorem count (k : Period) (ks : List Period) :
    (schedule (k::ks)).length = ks.length + (schedule ks).length := by
  rw [schedule,rows,List.length_append,List.length_map,tails_length]

theorem times : (schedule periods).length = 21 := by kernel_rfl

def Trial.steps (q : Trial) := q.fromSmaller.map Period.axis
def Trial.final (q : Trial) := (initial q.largest).walk q.steps

theorem proper_all (xs : List Period) : proper (xs.map Period.axis) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [proper,List.map_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨positive x,ih⟩

theorem calculated (q : Trial) : Deposits (initial q.largest) q.steps q.final :=
  deposits (start q.largest).ready (proper_all q.fromSmaller)

def point (p : Parts) (more : Bool) := if more then p.bump else p

def target (more neg : Bool) := integerOf neg (if more then ceiling else limit)

def score (p : Parts) (more neg : Bool) :=
  let d := (point p more).record neg
  decide (d.normalized = target more neg) && decide (d.valid = !more)

def check (q : Trial) :=
  let s := q.final
  let p := s.parts
  (decide (s.remaining = 0) && decide (p.read .nanoseconds + 1 ≤ 2^53)) &&
    ((score p false false && score p false true) && (score p true false && score p true true))

structure Score (q : Trial) : Prop where
  first : Started q.largest
  later : Deposits (initial q.largest) q.steps q.final
  exhausted : q.final.remaining = 0
  room : q.final.parts.read .nanoseconds + 1 ≤ 2^53
  amounts : ∀ more neg, ((point q.final.parts more).record neg).normalized = target more neg
  result : ∀ more neg, ((point q.final.parts more).record neg).valid = !more

private theorem checked {q : Trial} (ok : check q = true) : Score q := by
  unfold check at ok
  dsimp only at ok
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨finished,room⟩,⟨⟨a,b⟩,⟨c,d⟩⟩⟩
  refine ⟨start _,calculated _,finished,room,?_,?_⟩
  · intro more neg
    cases more <;> cases neg
    · exact a.1
    · exact b.1
    · exact c.1
    · exact d.1
  · intro more neg
    cases more <;> cases neg
    · exact a.2
    · exact b.2
    · exact c.2
    · exact d.2

theorem scored {qs : List Trial} (ok : qs.all check = true) : ∀ q ∈ qs, Score q := by
  rw [checked_all] at ok
  exact fun _ m => checked (ok _ m)

end JsProof.Test262.IntlDurationSplit
