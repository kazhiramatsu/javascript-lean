import Test262IteratorProposalStreamStep
import Test262IteratorProposalInterleaveFields

/-! Read the actual helper result in the caller's heap, preserving
the source's lexical state across each assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalPlain
open Objects
open IteratorTrace (Cell Memory)
open IteratorPlan (staticRead static_get)
open IteratorProposalStream (Hooks Advanced advance advanced)
open IteratorProposalClosing (Frame)
open IteratorProposalSequence (value)
open IteratorProposalInterleave (Expected Command)
open GeneratorMeta (guarded)

def Read (h : Memory) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  ∀ ops : Calls Cell, Get ops h i k (.object i) h.nodes.length (.normal v,h)

def dense (h : Memory) (i k : Nat) : List Nat → Bool
  | [] => true
  | n::ns => decide (staticRead h i (Assign.indexKey k) = some (value n)) && dense h i (k+1) ns

def Dense (h : Memory) (i k : Nat) : List Nat → Prop
  | [] => True
  | n::ns => Read h i (Assign.indexKey k) (value n) ∧ Dense h i (k+1) ns

theorem contents {h i k ns} (ok : dense h i k ns = true) : Dense h i k ns := by
  induction ns generalizing k with
  | nil => exact True.intro
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨static_get (of_decide_eq_true head),ih tail⟩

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

def run (ops : Hooks) (f : Frame) (h : Memory) : List Command → Option Memory
  | [] => some h
  | .peek .helper exp done :: cs => do
    let (i,g,t) ← advance ops f h
    guard (first t i exp)
    guard (decide (staticRead t i IteratorResult.doneKey = some (.primitive (.flag done))))
    run ops g t cs
  | _ => none

inductive Steps (ops : Hooks) : Frame → Memory → List Command → Memory → Prop where
  | nil : Steps ops f h [] h
  | more (step : Advanced ops f h i g t) (item : First t i exp)
      (flag : Read t i IteratorResult.doneKey (.primitive (.flag done)))
      (tail : Steps ops g t cs u) : Steps ops f h (.peek .helper exp done :: cs) u

theorem ran {ops f h cs z} (ok : run ops f h cs = some z) : Steps ops f h cs z := by
  induction cs generalizing f h with
  | nil => cases ok; exact .nil
  | cons command cs ih =>
    cases command with
    | close => cases ok
    | peek op expect done =>
      cases op with
      | helper =>
        rw [run] at ok
        obtain ⟨⟨i,g,t⟩,once,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,item,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,flag,ok⟩ := Assign.bind_some_iff.mp ok
        exact .more (advanced once) (value_read (guarded item))
          (static_get (of_decide_eq_true (guarded flag))) (ih ok)
      | _ => cases ok

end JsProof.Test262.IteratorProposalPlain
