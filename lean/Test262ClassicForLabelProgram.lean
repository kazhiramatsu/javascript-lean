import Test262ClassicForLabelLocal

/-!
A nonempty sequence of loop statements and comparisons. A failing
comparison throws before the next reset. The source has one loop
or three nested-loop experiments in the same Script environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

structure Job where
  how : Transfer
  cut : Nat
  limit : Nat
  layout : Layout
  expected : Text
  deriving Lean.ToExpr

def Job.counter (j : Job) := outer j.how j.cut j.limit j.layout

def Job.perform (j : Job) (s : State) := ClassicForLabel.perform j.how j.cut j.limit j.layout s

/-- A passed comparison requires actual completion of the preceding
statement. The next test starts from its state, including old writes. -/
def Job.check (j : Job) (s : State) : Option State :=
  match j.perform s with
  | (.normal _,t) => if t.text = j.expected then some t else none
  | _ => none

def Complete (j : Job) (s t : State) : Prop :=
  ∃ n r v, Execution j.counter.machine j.counter.labels n s.reset r ∧
    discharge (some "outer") r.exit = .normal v ∧ r.state = t ∧ t.text = j.expected

theorem performed (j : Job) (s : State) :
    ∃ n r, n ≤ j.limit+1 ∧ Execution j.counter.machine j.counter.labels n s.reset r ∧
      j.perform s = (discharge (some "outer") r.exit,r.state) :=
  outer_execution j.how j.cut j.limit j.layout s

theorem Job.check_iff {j : Job} {s t} : j.check s = some t ↔ Complete j s t := by
  obtain ⟨n,r,_,ran,eq⟩ := performed j s
  rw [Job.check,eq]
  constructor
  · intro yes
    cases d : discharge (some "outer") r.exit with
    | normal v =>
      rw [d] at yes
      dsimp only at yes
      split at yes
      · cases yes
        exact ⟨n,r,v,ran,d,rfl,by assumption⟩
      · cases yes
    | stop | next | leave | raised => rw [d] at yes;cases yes
  · rintro ⟨_,_,v,actual,d,rfl,good⟩
    obtain ⟨_,rfl⟩ := ran.deterministic actual
    simp only [d,good,↓reduceIte]

inductive Series : List Job → State → State → Prop
  | nil : Series [] s s
  | cons : Complete j s u → Series rest u t → Series (j::rest) s t

def execute : List Job → State → Option State
  | [],s => some s
  | j::jobs,s => do
    let t ← j.check s
    execute jobs t

theorem execute_iff {jobs s t} : execute jobs s = some t ↔ Series jobs s t := by
  induction jobs generalizing s with
  | nil => exact ⟨fun h => by cases h;exact .nil,fun h => by cases h;rfl⟩
  | cons j jobs ih =>
    constructor
    · intro ok
      rw [execute] at ok
      cases eq : j.check s with
      | none => rw [eq] at ok;cases ok
      | some u =>
        rw [eq] at ok
        exact .cons (Job.check_iff.mp eq) (ih.mp ok)
    · intro ok
      cases ok with
      | cons first rest =>
        rw [execute,Job.check_iff.mpr first]
        exact ih.mpr rest

structure Program where
  headVar : Bool
  first : Job
  rest : List Job
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  (execute (p.first :: p.rest) {}).isSome

def Observed (p : Program) := ∃ t, Series (p.first::p.rest) {} t

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases h : execute (p.first :: p.rest) {} with
    | none => rw [h] at ok;cases ok
    | some t => exact ⟨t,execute_iff.mp h⟩
  · rintro ⟨_,trace⟩
    rw [check,execute_iff.mpr trace]
    rfl

end JsProof.Test262.ClassicForLabel
