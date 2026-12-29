import Test262IteratorProposalInterleaveState

/-! Ordinary Get checks for a destructured step or a stored result,
including dense output contents and the done bit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInterleave
open Objects
open IteratorProposalSequence (Memory Read value)
open IteratorProposalGroups (dense Dense contents)
open IteratorPlan (staticRead static_get)

inductive Expected where
  | number (n : Nat)
  | undef
  | array (ns : List Nat)
  deriving Repr, Lean.ToExpr

inductive Command where
  | peek (op : Operation) (expect : Expected) (done : Bool)
  | close
  deriving Repr, Lean.ToExpr

def Command.op : Command → Operation
  | .close => .leave
  | .peek o _ _ => o

def first (h : Memory) (id : ObjectId) : Expected → Bool
  | .number n => decide (staticRead h id IteratorResult.valueKey = some (value n))
  | .undef => decide (staticRead h id IteratorResult.valueKey = some .undef)
  | .array ns =>
    match staticRead h id IteratorResult.valueKey with
    | some (.object j) =>
      decide (staticRead h j Assign.lengthKey = some (value ns.length)) && dense h j 0 ns
    | _ => false

def First (h : Memory) (id : ObjectId) : Expected → Prop
  | .number n => Read h id IteratorResult.valueKey (value n)
  | .undef => Read h id IteratorResult.valueKey .undef
  | .array ns =>
    ∃ j, Read h id IteratorResult.valueKey (.object j) ∧
      Read h j Assign.lengthKey (value ns.length) ∧ Dense h j 0 ns

theorem value_read {h id v} (ok : first h id v = true) : First h id v := by
  cases v with
  | undef | number => exact static_get (of_decide_eq_true ok)
  | array ns =>
    rw [first] at ok
    cases ev : staticRead h id IteratorResult.valueKey with
    | none => rw [ev] at ok; cases ok
    | some x =>
      rw [ev] at ok
      cases x with
      | object j =>
        obtain ⟨len,items⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨j,static_get ev,static_get (of_decide_eq_true len),contents items⟩
      | _ => cases ok

def observe (h : Memory) (id : ObjectId) : Command → Bool
  | .close => true
  | .peek _ exp done =>
    first h id exp && decide (staticRead h id IteratorResult.doneKey = some (.primitive (.flag done)))

def Observed (h : Memory) (id : ObjectId) : Command → Prop
  | .close => True
  | .peek _ exp done =>
    First h id exp ∧ Read h id IteratorResult.doneKey (.primitive (.flag done))

theorem observed {h id c} (ok : observe h id c = true) : Observed h id c := by
  cases c with
  | close => exact True.intro
  | peek =>
    obtain ⟨fst,snd⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨value_read fst,static_get (of_decide_eq_true snd)⟩

end JsProof.Test262.IteratorProposalInterleave
