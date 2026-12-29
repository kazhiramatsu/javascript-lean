import Test262ArrayLengthRestoreRead

/-!
Repeated Object.defineProperty on an array length. The check is over
the actual public invocation and its resulting heap. Each fresh
descriptor object remains in the next state and every previous object
is retained if this sequence passes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConfigGuard
open Objects Values
open Objects.Arrays
open ArrayLengthRestore (Memory ops items)

structure Program where
  ns : List Nat
  requests : List (Option Nat × Bool)
  deriving Repr, Lean.ToExpr

def shape : Option Nat × Bool → ArraySize.Shape
  | (none,b) => .configurable b
  | (some n,b) => .value (.ofNat n) b

def run (h : Memory) : List (Option Nat × Bool) → Bool
  | [] => true
  | r::rs =>
    let (j,t) := h.allocate (shape r).desc
    decide (SetLength.invoke ops 2 (.define .object (.object j)) t = some (.typeError,t)) &&
      run t rs

inductive Tried : Memory → List (Option Nat × Bool) → Memory → Prop where
  | nil : Tried h [] h
  | more : h.allocate (shape r).desc = (j,t) →
    h.node j = none → t.node j = some (shape r).desc →
    (∀ i old, h.node i = some old → t.node i = some old) →
    SetLength.Invoked ops 2 (.define .object (.object j)) t (.typeError,t) →
    Tried t rs z → Tried h (r::rs) z

theorem tried {h rs} (ok : run h rs = true) : ∃ z, Tried h rs z := by
  induction rs generalizing h with
  | nil => exact ⟨h,.nil⟩
  | cons r rs ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨z,done⟩ := ih tail
    exact ⟨z,.more rfl (h.allocate_fresh (shape r).desc) (h.node_allocate (shape r).desc)
      (fun _ _ hit => Heap.allocate_preserves hit (shape r).desc)
      (SetLength.invoked_iff.mp (of_decide_eq_true step)) done⟩

theorem Tried.preserves {h rs z} (ok : Tried h rs z) {i o} (hit : h.node i = some o) :
    z.node i = some o := by
  induction ok with
  | nil => exact hit
  | more _ _ _ same _ _ ih => exact ih (same _ _ hit)

def initial (o : Object) := ArraySize.base.setNode 2 o

def check (p : Program) : Bool :=
  match Arrays.literal (some 1) (items p.ns) with
  | none => false
  | some o => run (initial o) p.requests

def Verified (p : Program) : Prop :=
  ∃ o z, Arrays.literal (some 1) (items p.ns) = some o ∧
    lengthOf o = some ((items p.ns).length,true) ∧
    Tried (initial o) p.requests z ∧ z.node 2 = some o ∧
    ∀ i old, (initial o).node i = some old → z.node i = some old

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases eq : Arrays.literal (some 1) (items p.ns) with
  | none => rw [eq] at ok;cases ok
  | some o =>
    rw [eq] at ok
    obtain ⟨z,done⟩ := tried ok
    exact ⟨o,z,eq,(literal_length eq).1,done,done.preserves rfl,fun _ _ hit => done.preserves hit⟩

end JsProof.Test262.ArrayConfigGuard
