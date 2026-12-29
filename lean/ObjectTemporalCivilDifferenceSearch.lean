import ObjectTemporalCivilDifferenceCompare

/-!
The bounded evaluator either supplies the entire sequence of trials
or returns none. The derivation has no fuel parameter and requires the
first excluded trial, including a zero answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)

def next (back : Bool) (i : Int) := if back then i - 1 else i + 1

def search (test : Int → Option Bool) (back : Bool) : Nat → Int → Option Int
  | 0,_ => none
  | fuel+1,i => do
    let j := next back i
    let past ← test j
    if past then return i
    search test back fuel j

inductive Searched (crossed : Int → Bool → Prop) (back : Bool) : Int → Int → Prop where
  | last {i} (stopped : crossed (next back i) true) : Searched crossed back i i
  | step {i k} (within : crossed (next back i) false)
      (more : Searched crossed back (next back i) k) : Searched crossed back i k

theorem searched {test : Int → Option Bool} {crossed : Int → Bool → Prop} {back : Bool}
    {fuel : Nat} {i k : Int} (law : ∀ j p, test j = some p → crossed j p)
    (ok : search test back fuel i = some k) : Searched crossed back i k := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [search] at ok
    obtain ⟨p,h,ok⟩ := Shift.unpack ok
    cases p with
    | true => cases ok;exact .last (law _ _ h)
    | false => exact .step (law _ _ h) (ih ok)

def years (s : System) (a b : DateValue) (unit : Measure) :=
  if unit = .year then search (fun i => surpasses s a b i 0) (backwards a b) 128 0
  else some 0

def months (s : System) (a b : DateValue) (unit : Measure) (y : Int) :=
  if unit = .year ∨ unit = .month then search (surpasses s a b y) (backwards a b) 192 0
  else some 0

def Years (s : System) (a b : DateValue) (unit : Measure) (y : Int) :=
  if unit = .year then Searched (fun i => Compared s a b i 0) (backwards a b) 0 y else y = 0

def Months (s : System) (a b : DateValue) (unit : Measure) (y m : Int) :=
  if unit = .year ∨ unit = .month then Searched (Compared s a b y) (backwards a b) 0 m else m = 0

variable {s : System} {a b : DateValue} {unit : Measure} {y m : Int}

theorem yearSteps (ok : years s a b unit = some y) : Years s a b unit y := by
  unfold years at ok
  unfold Years
  split at ok <;> rename_i h
  · rw [ite_eq_left h]
    exact searched (test := fun i => surpasses s a b i 0) (fun _ _ => compared) ok
  · rw [ite_eq_right h]
    exact (Option.some.inj ok).symm

theorem monthSteps (ok : months s a b unit y = some m) : Months s a b unit y m := by
  unfold months at ok
  unfold Months
  split at ok <;> rename_i h
  · rw [ite_eq_left h]
    exact searched (test := surpasses s a b y) (fun _ _ => compared) ok
  · rw [ite_eq_right h]
    exact (Option.some.inj ok).symm

end JsProof.Objects.Temporal.Civil.Difference
