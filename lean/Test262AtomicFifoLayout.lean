import Test262AtomicFifoExact

/-!
Count, admission gate and wait cell occupy disjoint spans. Every agent waits without a timeout. A scheduling cut can delay a successful wait registration after publishing the first report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

open AtomicRetry (Cells location Ready Weave Clear Joint block resume)

inductive Kind where
  | spin
  | lock (big : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def agents := [0,1,2]

def Kind.view : Kind → View
  | .lock true => .words
  | _ => .cells

def Kind.layout : Kind → Layout
  | .spin => ⟨false,true,5⟩
  | .lock b => (Kind.lock b).view.layout

def Kind.counter : Kind → Nat
  | .spin => 4
  | .lock _ => 1

def Kind.gate : Kind → Nat → Nat
  | .spin,i => 1+i
  | .lock _,_ => 2

def Kind.span (k : Kind) (little : Bool) (i : Nat) :=
  k.layout.fixed.span little i

def Kind.cells (k : Kind) (little : Bool) : Cells k.view Nat where
  word := fun _ => k.span little 0
  count := k.span little k.counter
  width := by cases k with | spin => rfl | lock b => cases b <;> rfl
  aligned := by intro _; cases k with | spin => rfl | lock b => cases b <;> rfl
  separate := by
    intro _
    cases k with
    | spin => exact .inr (.inr (of_decide_eq_true rfl))
    | lock b => cases b <;> exact .inr (.inr (Nat.le_refl _))

def ValidOrder (k : Kind) (firsts : List Nat) :=
  firsts.Perm agents ∧ (k = .spin → firsts = agents)

theorem direct (k : Kind) : ValidOrder k agents := ⟨.refl _,fun _ => rfl⟩

theorem addresses (k : Kind) (little : Bool) :
    (k.span little 0).start = 0 ∧ (k.span little k.counter).start =
      (location k.layout k.counter).offset ∧
    AtomicAccess.access .add k.layout.target (AtomicViews.indexOf (.ofNat k.counter)) () =
      (.ok (location k.layout k.counter),()) ∧
    AtomicAccess.access .load k.layout.target (AtomicViews.indexOf (.ofNat k.counter)) () =
      (.ok (location k.layout k.counter),()) ∧
    AtomicAccess.access .wait k.layout.target AtomicCell.firstIndex () =
      (.ok (location k.layout 0),()) ∧
    (Notice.mk (.nat 0) (.nat 1)).check k.layout = some (0,.finite 1) := by
  cases k with
  | spin => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | lock b => cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem single (k : Kind) (little : Bool) (member : i ∈ agents) :
    let a := k.gate i
    let addr := location k.layout a
    let request := AtomicViews.indexOf (.ofNat a)
    (k.span little a).Apart (k.span little 0) ∧
    (k.span little a).Apart (k.span little k.counter) ∧
    (k.span little a).width = k.view.format.width ∧
    AtomicAccess.access .store k.layout.target request () = (.ok addr,()) ∧
    AtomicAccess.access .load k.layout.target request () = (.ok addr,()) ∧
    AtomicAccess.access .compareExchange k.layout.target request () = (.ok addr,()) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 := by
    simpa only [agents,List.mem_cons,List.not_mem_nil,or_false] using member
  cases k with
  | spin =>
    rcases choices with rfl|rfl|rfl <;>
      exact ⟨.inr (.inr (of_decide_eq_true rfl)),.inr (.inl (of_decide_eq_true rfl)),rfl,rfl,rfl,rfl⟩
  | lock b =>
    cases b <;> rcases choices with rfl|rfl|rfl <;>
      exact ⟨.inr (.inr (of_decide_eq_true rfl)),.inr (.inr (Nat.le_refl _)),rfl,rfl,rfl,rfl⟩

theorem returns (k : Kind) (i : Nat) :
    AtomicRetry.delay none = some .infinity ∧
    AtomicCell.integer k.view.format (k.view.word 0) = some 0 ∧
    ∃ r, block (i+1) .infinity k.layout 0 (inspected k.layout 0).reply.result = some r ∧
      resume r (called i) = some (ascii "ok") ∧
      (∀ e t, resume r e = some t → e = called i ∧ t = ascii "ok") := by
  refine ⟨rfl,by cases k.view <;> rfl,⟨i+1,ascii "ok"⟩,?_,ite_eq_left rfl,?_⟩
  · cases k with | spin => rfl | lock b => cases b <;> rfl
  · exact fun _ _ h => AtomicRetry.wake_only h

theorem readiness (k : Kind) (little : Bool) (arrived : List Nat) :
    ∃ rs actions t, Ready k.view 3 0 rs ∧ Weave arrived rs actions ∧
      Joint (k.cells little) actions zeros t ∧ Clear (k.cells little) t ∧
      (k.cells little).count.read t = 3 := by
  have proof : ∃ rs, Ready k.view 3 0 rs :=
    ⟨_,.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl)
      (.add (of_decide_eq_true rfl) .seen))⟩
  obtain ⟨rs,ready⟩ := proof
  have woven := AtomicRetry.load_first arrived rs
  obtain ⟨t,memory,zero,count⟩ :=
    woven.physical (k.cells little) ready (Nat.le_succ 3)
  exact ⟨_,_,_,ready,woven,memory,zero,count⟩

end JsProof.Test262.AtomicFifo
