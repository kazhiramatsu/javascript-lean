import JFlowCondition

/-!
Short-circuit tests, comma and conditional expressions. The generated
conditions follow the actual order, including abrupt exits in a test.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Branches
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Condition
variable {m : Module} {keys : List String} {a b c : Flow.Expr}

def inverse : Comma.Result → Comma.Result
  | .error err => .error err
  | .ok v => .ok (flag (!Flow.truth v))

def negate (arg : Test m keys a) : Test m keys (.unary .not a) where
  compute f := inverse (arg.compute f)
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate frame
    rw [eval,evaluate,Runs.force_bind_iff]
    have first := arg.runs gate frame
    cases hit : arg.compute f with
    | error err =>
      rw [hit] at first
      exact Application.stop first
    | ok v =>
      rw [hit] at first
      exact first.thenDo .done
  required := by
    intro cs s f out t frame run
    rw [eval,evaluate,Runs.force_bind_iff] at run
    obtain ⟨_,_,head⟩ := Application.prefix_run run
    exact arg.required frame head

def continueIf (isAnd : Bool) (first second : Comma.Result) : Comma.Result :=
  match first with
  | .error err => .error err
  | .ok v => if Flow.truth v = isAnd then second else .ok v

def logical (isAnd : Bool) (left : Test m keys a) (right : Test m keys b) :
    Test m keys (.binary (if isAnd then .andOp else .orOp) a b) where
  compute f := continueIf isAnd (left.compute f) (right.compute f)
  needs cs h f := left.needs cs h f ∧ after (left.compute f)
    (fun v => Flow.truth v = isAnd → right.needs cs h f)
  covered := by
    intro cs ok h f
    exact ⟨left.covered ok _ _,after_iff.mpr (fun _ _ _ => right.covered ok _ _)⟩
  runs := by
    intro cs s input gate frame
    have l := left.runs gate.1 frame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases first : left.compute input with
    | error err =>
      rw [first] at l
      exact Application.stop l
    | ok v =>
      rw [first] at l
      apply l.thenDo
      have branch (selected : Flow.truth v = isAnd) :=
        right.runs (after_iff.mp gate.2 v first selected) frame
      rw [continueIf]
      cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
        rw [Flow.combine,shortCircuit] <;> cases value : Flow.truth v <;>
        first | exact .done | exact branch value
  required := by
    intro cs s f out t frame run
    rw [eval,evaluate,Runs.force_bind_iff] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := left.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v got selected
    have head := left.runs gate frame
    rw [got] at head
    have next := (Application.next_iff head).mp run
    cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] at next <;>
      rw [Flow.combine,shortCircuit,selected] at next <;> exact right.required frame next

def pick (source : Comma.Result) (yes no : Answer) : Answer :=
  match source with
  | .error err => .error err
  | .ok v => if Flow.truth v then yes else no

theorem pick_big (x : Int) (yes no : Answer) :
    pick (.ok (big x)) yes no = if decide (x ≠ 0) then yes else no := by
  rw [pick,Comma.truth]
  rfl

theorem skip_both (error : BinaryScript.Fault) (yes no : Answer) :
    pick (.error error) yes no = .error error := rfl

def conditional (test : Test m keys c) (yes : Calculation m keys a) (no : Calculation m keys b) :
    Calculation m keys (.choose c a b) where
  compute f := pick (test.compute f) (yes.compute f) (no.compute f)
  needs cs h f := test.needs cs h f ∧ after (test.compute f)
    (fun v => if Flow.truth v then yes.needs cs h f else no.needs cs h f)
  covered := by
    intro cs ok h f
    refine ⟨test.covered ok _ _,after_iff.mpr ?_⟩
    intro v _
    split
    · exact yes.covered ok _ _
    · exact no.covered ok _ _
  runs := by
    intro cs s f gate frame
    have head := test.runs gate.1 frame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases hit : test.compute f with
    | error err =>
      rw [hit] at head
      exact Application.stop head
    | ok v =>
      rw [hit] at head
      apply head.thenDo
      have need := after_iff.mp gate.2 v hit
      rw [pick]
      cases eq : Flow.truth v <;> rw [eq] at need
      · exact no.runs need frame
      · exact yes.runs need frame
  required := by
    intro cs s f out t frame run
    rw [eval,evaluate,Runs.force_bind_iff] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := test.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v hit
    have head := test.runs gate frame
    rw [hit] at head
    have next := (Application.next_iff head).mp run
    cases eq : Flow.truth v <;> rw [eq] at next
    · exact no.required frame next
    · exact yes.required frame next

def discarded (first : Comma.Result) (second : Answer) : Answer :=
  match first with
  | .ok _ => second
  | .error err => .error err

def comma (left : Test m keys a) (right : Calculation m keys b) :
    Calculation m keys (.comma a b) where
  compute f := discarded (left.compute f) (right.compute f)
  needs cs h f := left.needs cs h f ∧ after (left.compute f) (fun _ => right.needs cs h f)
  covered := by
    intro cs gate h f
    exact ⟨left.covered gate _ _,after_iff.mpr (fun _ _ => right.covered gate _ _)⟩
  runs := by
    intro cs s f gate frame
    have first := left.runs gate.1 frame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases hit : left.compute f with
    | error err =>
      rw [hit] at first
      exact Application.stop first
    | ok v =>
      rw [hit] at first
      exact first.thenDo (right.runs (after_iff.mp gate.2 v hit) frame)
  required := by
    intro cs s f out t frame run
    rw [eval,evaluate,Runs.force_bind_iff] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := left.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v hit
    have head := left.runs gate frame
    rw [hit] at head
    exact right.required frame ((Application.next_iff head).mp run)

end JsProof.JSCert.FlowBridge.Branches
