import Test262OperatorHooksEffects

/-!
An expected exception must originate in the operator evaluation itself. Errors while constructing an unreachable diagnostic cannot count as success. Completion of each accepted if or handled catch yields undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

inductive Expect where
  | numeric (n : Number)
  | logical (b : Bool)
  | caught (s : Text)
  | typeError
  deriving Repr, Lean.ToExpr

def Expect.holds (c : Result) (h : Store) (e : Expect) : Bool :=
  match e,c with
  | .numeric n,.normal (.primitive (.number x)) => x.strictEqual n
  | .logical b,.normal (.primitive (.flag x)) => x == b
  | .caught s,.throwValue (.primitive (.text t)) => decide (t = s)
  | .typeError,.typeError => decide ((world h).instanceTest (.object 7) 5 = some true)
  | _,_ => false

structure Trial where
  operand : Literal
  mode : Mode
  expected : Expect
  deriving Repr, Lean.ToExpr

abbrev Program := List Trial

def fromTrace : Program → Trace → Option Trace
  | [],prev => some prev
  | row :: rest,prev =>
    match evaluate row.operand row.mode prev with
    | none => none
    | some (result,after) =>
      if row.expected.holds result after then fromTrace rest after.extra else none

inductive Completed : Program → Trace → Trace → Prop where
  | done : Completed [] prev prev
  | step {row : Trial} {after : Store} :
      Applied row.operand (heap row.operand row.mode.bound prev) row.mode (result,after) →
      row.expected.holds result after = true → Completed rest after.extra last →
      Completed (row :: rest) prev last

theorem fromTrace_iff {p prev last} :
    fromTrace p prev = some last ↔ Completed p prev last := by
  constructor
  · induction p generalizing prev with
    | nil => intro ok; cases ok; exact .done
    | cons row rest ih =>
      rw [fromTrace]
      cases hit : evaluate row.operand row.mode prev with
      | none => intro ok; cases ok
      | some step =>
        obtain ⟨c,h⟩ := step
        dsimp only
        split
        next good => exact fun ok => .step (evaluate_iff.mp hit) good (ih ok)
        next => intro ok; cases ok
  · intro ok
    induction ok with
    | done => rfl
    | step hit good _ ih => rw [fromTrace,evaluate_iff.mpr hit]; exact (ite_eq_left good).trans ih

def trace : Program → Trace → Trace
  | [],events => events
  | row :: rest,events => trace rest (events ++ row.mode.trace row.operand)

theorem Completed.effects (ok : Completed p prev last) :
    last = trace p prev := by
  induction ok with
  | done => rfl
  | step hit _ _ ih =>
    have h := kept (evaluate_iff.mpr hit)
    rw [trace,← h]
    exact ih

def approved (p : Program) := (fromTrace p []).isSome
def Runs (p : Program) := Completed p [] (trace p [])

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases h : fromTrace p [] with
    | none => intro ok; cases ok
    | some last =>
      intro _
      have done := fromTrace_iff.mp h
      rw [done.effects] at done
      exact done
  · intro ok
    unfold approved
    rw [fromTrace_iff.mpr ok]
    rfl

end JsProof.Test262.OperatorHooks
