import Test262AnnexCaptureRun

/-!
The first snapshot identifies the closure, but the second and third hold the assigned number. Its lexical binding has changed while the outer binding still calls the same function. For every natural count there is a further successful sequence of that many calls with the same reference, return value and snapshots.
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

structure Effects (p : Program) (x a b z : Frame) : Prop where
  firstSnapshot : Slot a.state "initialBV" (.object x.ref)
  rebound : a.cell = num p.assigned
  changed : Slot b.state "initialBV" (num p.assigned)
  second : p.first.value = p.block.result.value
  current : p.current.value = num p.assigned
  last : p.last.value = p.block.result.value
  final : Live p.home z p.block.result.value (num p.assigned) (num p.assigned)
  identity : z.ref = x.ref
  cell : z.cell = num p.assigned
  checked : z.state.checked = 3
  dropped : p.home = .caller → z.state.locals = {}

theorem effects (openFrame : Opened p s t u x) (steps : Steps p x a b c) :
    Effects p x a b (bump c) := by
  obtain ⟨ready,ref,count⟩ := openFrame.live
  obtain ⟨_,_,_,first⟩ := steps.first
  obtain ⟨_,_,second⟩ := steps.second
  obtain ⟨_,_,last⟩ := steps.third
  have afterFirst := (ready.called first).2
  rw [openFrame.copy.2.2] at afterFirst
  obtain ⟨firstResult,afterSecond⟩ := afterFirst.release.called second
  rw [release_cell,first.assigned] at afterSecond
  have value := Option.some.inj (steps.current.symm.trans afterSecond.bump.now.read)
  obtain ⟨lastResult,afterThird⟩ := afterSecond.bump.bump.called last
  change Live _ _ _ b.cell _ at afterThird
  rw [second.assigned] at afterThird
  refine ⟨afterFirst.first,first.assigned,afterSecond.first,firstResult,value,lastResult,
    afterThird.bump,?_,last.assigned,?_,?_⟩
  · exact last.kept.trans (second.kept.trans ((release_ref ..).trans first.kept))
  · change c.state.checked+1 = 3
    rw [last.frames.2.2.2]
    dsimp only [bump]
    rw [second.frames.2.2.2,release_checked,first.frames.2.2.2,count]
  · intro wrapped
    change c.state.locals = {}
    rw [last.frames.2.2.1]
    change b.state.locals = {}
    rw [second.frames.2.2.1,wrapped,release]

theorem Runs.observed (done : Runs p z) : ∃ x a b, Effects p x a b z := by
  obtain ⟨_,_,_,_,_,_,_,opened,steps,rfl⟩ := done
  exact ⟨_,_,_,effects opened steps⟩

theorem Runs.reusable (done : Runs p z) (count : Nat) :
    ∃ later, Repeat p.home p.assigned p.block.result.value count z later ∧
      Live p.home later p.block.result.value (num p.assigned) (num p.assigned) ∧
      later.ref = z.ref ∧ later.cell = num p.assigned ∧ later.state.checked = 3 := by
  obtain ⟨_,_,_,observed⟩ := done.observed
  obtain ⟨_,trace⟩ := observed.final.repeat p.assigned count
  obtain ⟨live,stable,ref,checked⟩ := trace.stable observed.final observed.cell
  exact ⟨_,trace,live,ref,stable,checked.trans observed.checked⟩

end JsProof.Test262.AnnexCapture
