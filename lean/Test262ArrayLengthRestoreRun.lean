import Test262ArrayLengthRestoreBuild
import Test262DescriptorCopies

/-!
The snapshot and the two direct reads use the heap of the TypeError.
The failed resize retains the blocking element, removes all higher array
indices, and restores the length to one past the blocker.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLengthRestore
open Objects Values
open Objects.Arrays
open Assign (lengthKey)
open DescriptorCopies (save save_iff Saved field)
open DescriptorScripts (attributes)

inductive Expected where
  | direct (size proto : Nat)
  | copied (size : Nat) (enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  ns : List Nat
  slot : Nat
  size : Nat
  many : Bool
  expected : Expected
  deriving Repr, Lean.ToExpr

def reads (h : Memory) (i n : Nat) : Bool :=
  decide (Objects.get ArraySize.inert h i lengthKey (.object i) 3 = some (.normal (Barrier.value n),h))

def fields (o : Object) (n : Nat) (e c : Bool) : Prop :=
  field o .value = some (Barrier.value n) ∧
  field o .writable = some (.primitive (.flag true)) ∧
  field o .enumerable = some (.primitive (.flag e)) ∧
  field o .configurable = some (.primitive (.flag c))

instance (o : Object) (n : Nat) (e c : Bool) : Decidable (fields o n e c) := by
  unfold fields
  infer_instance

def observe (h : Memory) : Expected → Bool
  | .direct n p => reads h 1 n && reads h 0 p
  | .copied n e c =>
    match save h 1 lengthKey with
    | none => false
    | some a => decide (fields (attributes a.source) n e c)

def Observed (h : Memory) : Expected → Prop
  | .direct n p =>
    Get ArraySize.inert h 1 lengthKey (.object 1) 3 (.normal (Barrier.value n),h) ∧
    Get ArraySize.inert h 0 lengthKey (.object 0) 3 (.normal (Barrier.value p),h)
  | .copied n e c => ∃ a, Saved h 1 lengthKey a ∧
    a.heap.node a.id = some (attributes a.source) ∧ fields (attributes a.source) n e c

theorem observed {h v} (ok : observe h v = true) : Observed h v := by
  cases v with
  | direct =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨Objects.get_iff.mpr (of_decide_eq_true x),Objects.get_iff.mpr (of_decide_eq_true y)⟩
  | copied =>
    unfold observe at ok
    cases eq : save h 1 lengthKey with
    | none => rw [eq] at ok;cases ok
    | some a =>
      rw [eq] at ok
      have got := save_iff.mp eq
      obtain ⟨_,_,_,_,_,post,_⟩ := got
      exact ⟨a,save_iff.mp eq,post,of_decide_eq_true ok⟩

def run (p : Program) : Option Memory := do
  let next ← prepare p.ns p.slot
  Barrier.attempt (world next p.size) 1 p.size

def check (p : Program) : Bool :=
  match run p with
  | none => false
  | some z => observe z p.expected

def Remaining (h : Memory) (n : Nat) (t : Memory) : Prop :=
  ∃ o z k j d, h.node 1 = some o ∧ t.node 1 = some z ∧ k.arrayIndex = some j ∧
    n ≤ j ∧ d.configurable = false ∧ o.own k = some d ∧ z.own k = some d ∧
    lengthOf z = some (j+1,true) ∧ Fits z (j+1) ∧
    (∀ q, q ≠ lengthKey → eligible j q = false → z.own q = o.own q) ∧
    (∀ q, eligible (j+1) q = true → z.own q = none)

def Verified (p : Program) : Prop :=
  ∃ next z, Prepared p.ns p.slot p.size next ∧ Rejected p.many next p.size z ∧
    Remaining (world next p.size) p.size z ∧ Observed z p.expected

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases runEq : run p with
  | none => rw [runEq] at ok;cases ok
  | some z =>
    rw [runEq] at ok
    obtain ⟨next,built,cut⟩ := Assign.bind_some_iff.mp runEq
    have ev := Barrier.evidence cut
    exact ⟨next,z,prepared _ built,rejected _ ev,ev.retains,observed ok⟩

end JsProof.Test262.ArrayLengthRestore
