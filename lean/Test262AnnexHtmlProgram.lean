import Test262AnnexHtmlRun

/-!
The only allowed var declarations initialize a fresh, ordinary object
with an own throwing toString. A free identifier must resolve to the
actual binding. A literal method call receives the string primitive,
while Function.prototype.call receives its explicit thisArgument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml
open Values (Text)

inductive Argument where
  | undef | null | str (s : Text) | number (n : Nat) | variableRef (id : String)
  deriving Lean.ToExpr

inductive Target where
  | literal (s : Text)
  | explicitThis (r : Argument)
  deriving Lean.ToExpr

inductive Decl where
  | empty | throwing (id : String)
  deriving Lean.ToExpr

structure Assertion where
  source : Target
  name : String
  arg : Argument
  expected : Outcome
  deriving Lean.ToExpr

structure Program where
  decl : Decl
  assertions : List Assertion
  deriving Lean.ToExpr

def Argument.resolve (d : Decl) : Argument → Option Input
  | .undef => some .undef
  | .null => some .null
  | .str s => some (.str s)
  | .number n => some (.number n)
  | .variableRef name => match d with
    | .throwing x => if name = x then some .hook else none
    | .empty => none

def Target.receiver (d : Decl) : Target → Option Input
  | .literal s => some (.str s)
  | .explicitThis r => r.resolve d

def evaluate (d : Decl) (a : Assertion) : Option ResultTrace :=
  match method a.name, a.source.receiver d, a.arg.resolve d with
  | some m, some r, some v => run m r v
  | _,_,_ => none

def Observed (d : Decl) (a : Assertion) (trace : ResultTrace) :=
  ∃ m r v, method a.name = some m ∧ a.source.receiver d = some r ∧
    a.arg.resolve d = some v ∧ Created m r v trace

theorem evaluate_iff {d a t} : evaluate d a = some t ↔ Observed d a t := by
  constructor
  · intro eq
    cases hm : method a.name with
    | none => simp [evaluate,hm] at eq
    | some m =>
      cases hr : a.source.receiver d with
      | none => simp [evaluate,hm,hr] at eq
      | some r =>
        cases hv : a.arg.resolve d with
        | none => simp [evaluate,hm,hr,hv] at eq
        | some v =>
          simp [evaluate,hm,hr,hv] at eq
          exact ⟨m,r,v,hm,hr,hv,run_iff.mp eq⟩
  · rintro ⟨m,r,v,hm,hr,hv,exec⟩
    simp [evaluate,hm,hr,hv,run_iff.mpr exec]

def matchesExpectation (d : Decl) (a : Assertion) :=
  (evaluate d a).any (fun t => decide (t.result = a.expected))

inductive Completed (d : Decl) : List Assertion → List ResultTrace → Prop where
  | done : Completed d [] []
  | step : Observed d a t → t.result = a.expected → Completed d rest later →
      Completed d (a::rest) (t::later)

theorem all_iff {d xs} :
    List.all xs (matchesExpectation d) = true ↔ ∃ ts, Completed d xs ts := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨[],.done⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ok,ts,rest⟩
      unfold matchesExpectation at ok
      cases h : evaluate d x with
      | none => simp [h] at ok
      | some t =>
        simp [h] at ok
        exact ⟨_,.step (evaluate_iff.mp h) ok rest⟩
    · rintro ⟨_,h⟩
      cases h with
      | step one eq tail =>
        exact ⟨by simp [matchesExpectation,evaluate_iff.mpr one,eq],_,tail⟩

theorem trace_unique {d xs ts us} (a : Completed d xs ts) (b : Completed d xs us) : ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | step one _ _ ih =>
    cases b with
    | step other _ rest =>
      have eq := Option.some.inj ((evaluate_iff.mpr one).symm.trans (evaluate_iff.mpr other))
      rw [eq,ih rest]

def check (p : Program) : Bool := !p.assertions.isEmpty && p.assertions.all (matchesExpectation p.decl)

theorem checked {p} : check p = true ↔ p.assertions ≠ [] ∧
    ∃ trace, Completed p.decl p.assertions trace := by
  rw [check,Bool.and_eq_true,all_iff]
  simp

end JsProof.Test262.AnnexHtml
