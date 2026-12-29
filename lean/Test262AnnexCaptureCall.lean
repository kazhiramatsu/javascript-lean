import Test262AnnexParameterSlots

/-!
A published zero-argument closure holds the selected lexical binding by reference. Every invocation records its incoming value, writes the same captured cell, records the current value and returns the saved literal. The outer variable and shared function object stay intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCapture
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)
open AnnexParameter (Slot store Stored stored_iff assertValue asserted_iff)
open AnnexScript (Saved)

structure Program where
  home : Home
  block : Block
  assigned : Nat
  first : Literal
  current : Literal
  last : Literal
  deriving Lean.ToExpr

/-- The lexical f survives as part of the closure even after returning
from the surrounding anonymous procedure. -/
structure Frame where
  ref : Nat
  cell : V
  state : State

def call (n : Nat) (callee : V) (x : Frame) : Option (V × Frame) := do
  guard (Properties.same callee (.object x.ref))
  let s ← store "initialBV" x.cell x.state
  let y := {x with cell := num n,state := s}
  let t ← store "currentBV" y.cell y.state
  let result ← invoke t callee
  pure (result,{y with state := t})

structure Called (n : Nat) (callee : V) (x : Frame) (r : V) (y : Frame) : Prop where
  target : callee = .object x.ref
  kept : y.ref = x.ref
  assigned : y.cell = num n
  effects : ∃ s, Stored "initialBV" x.cell x.state s ∧ Stored "currentBV" y.cell s y.state
  returned : invoke y.state callee = some r

theorem call_iff : call n callee x = some (r,y) ↔ Called n callee x r y := by
  constructor
  · intro ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    obtain ⟨_,value,eq⟩ := unpack ok
    cases eq
    exact ⟨(Properties.same_iff ..).mp (allowed same),rfl,rfl,⟨_,stored_iff.mp first,
      stored_iff.mp last⟩,value⟩
  · rintro ⟨rfl,ref,cell,⟨s,first,last⟩,value⟩
    rw [cell] at last
    exact repack (permit ((Properties.same_iff ..).mpr rfl)) (repack (stored_iff.mpr first)
      (repack (stored_iff.mpr last) (repack value
        (by cases y;cases ref;cases cell;rfl))))

theorem Called.unique (a : Called n q x r y) (b : Called n q x u z) : r = u ∧ y = z := by
  have h := (call_iff.mpr a).symm.trans (call_iff.mpr b)
  cases h
  exact ⟨rfl,rfl⟩

theorem Called.frames (done : Called n q x r y) :
    y.state.functions = x.state.functions ∧ y.state.returns = x.state.returns ∧
    y.state.locals = x.state.locals ∧ y.state.checked = x.state.checked := by
  obtain ⟨_,first,last⟩ := done.effects
  obtain ⟨l,f,t,a⟩ := first.frames
  obtain ⟨l',f',t',a'⟩ := last.frames
  exact ⟨f'.trans f,t'.trans t,l'.trans l,a'.trans a⟩

theorem Called.result (done : Called n q x r y) (ready : Saved x.state x.ref ret) :
    q = .object x.ref ∧ Saved y.state y.ref ret ∧ r = ret := by
  have kept := ready.frame done.frames.1 done.frames.2.1
  have returns := done.returned
  rw [done.target] at returns
  exact ⟨done.target,by rw [done.kept];exact kept,Option.some.inj (returns.symm.trans kept.2)⟩

theorem Called.samples (done : Called n q x r y)
    (a : Slot x.state "initialBV" old) (b : Slot x.state "currentBV" now) :
    Slot y.state "initialBV" x.cell ∧ Slot y.state "currentBV" (num n) := by
  obtain ⟨_,first,last⟩ := done.effects
  exact ⟨(a.store first).keep last (by decide),by rw [← done.assigned]; exact (b.keep first (by decide)).store last⟩

theorem Called.outer (done : Called n q x r y) (before : Cell home .f x.state old) :
    Cell home .f y.state old := by
  obtain ⟨_,first,last⟩ := done.effects
  exact last.cell (first.cell before (by decide)) (by decide)

theorem Called.capture (done : Called n q x r y) (had : Slot x.state "varBinding" old) :
    Slot y.state "varBinding" old := by
  obtain ⟨_,first,last⟩ := done.effects
  exact (had.keep first (by decide)).keep last (by decide)

end JsProof.Test262.AnnexCapture
