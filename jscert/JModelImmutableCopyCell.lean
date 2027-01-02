import JModelImmutableCopyBytes

/-!
Separate the transfer of the source's slots from the copied bytes.
The optional comparison buffer occupies its own address. These steps
must exist and every allowed store must satisfy the observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableCopyCell
open Test262 Test262.BufferCopy Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Move Objects.DataViews
open AsyncMachine (Ends)
open Flow.Linear (Code)
open ImmutableCopyPaint (PaintedBy painted_iff)
open ImmutableCopyBytes (Saved saved_iff Moved moved_iff)

variable {p : BufferCopy.Program} {r : Row} {le : Bool} {h saved after : Bytes}
  {old target : Buffer}

structure Step (p : BufferCopy.Program) (r : Row) (le : Bool)
    (h saved after : Bytes) (old target : Buffer) : Prop where
  extent : Lengths p.large p.n r.arg
  initial : Made p.n 0 r.maker (r.maker.limit p.n) (r.maker.initial p.n 0)
  view : (live 0 p.n (r.maker.limit p.n)).length = some p.n
  painted : PaintedBy 0 0 (patternAt 0 p.n) (r.maker.initial p.n 0) h
  snapped : Saved p.n (r.arg.getD p.n) h p.large saved
  transferred : Ends (ImmutableTransfer.run .immutable (receiver p.n (r.maker.limit p.n))
    (requested r.arg)) () ⟨old,.ok target⟩ ()
  copied : Moved 0 2 p.n (r.arg.getD p.n) saved after
  aligned : ∀ i, i < p.n → peek 0 h le i = peek 0 h true i

theorem step_iff : Step p r le h saved after old target ↔
    Cell p.large p.n r.maker r.arg le h saved after old target := by
  constructor
  · intro z
    exact ⟨z.extent,z.initial,z.view,painted_iff.mp z.painted,saved_iff.mp z.snapped,
      ImmutableTransfer.exact_iff.mp z.transferred,moved_iff.mp z.copied⟩
  · intro z
    refine ⟨z.extent,z.init,z.view,painted_iff.mpr z.stores,saved_iff.mpr z.expected,
      ImmutableTransfer.exact_iff.mpr z.invoke,moved_iff.mpr z.bytes,?_⟩
    intro i _
    rw [peek,peek,lane_read,lane_read]

def Trial (p : BufferCopy.Program) (r : Row) :=
  Lengths p.large p.n r.arg ∧
  (∀ le, ∃ h saved after old target, Step p r le h saved after old target) ∧
  ∀ le h saved after old target, Step p r le h saved after old target →
    Verified p.large p.n r.arg le after old target

theorem trial_iff : Trial p r ↔ Checked p r := by
  constructor
  · rintro ⟨bounds,existsRun,verifies⟩
    refine ⟨bounds,?_,fun l a b c d e z => verifies l a b c d e (step_iff.mpr z)⟩
    intro l
    obtain ⟨h,s,t,src,dst,done⟩ := existsRun l
    exact ⟨h,s,t,src,dst,step_iff.mp done⟩
  · intro trial
    refine ⟨trial.bounds,?_,fun l a b c d e z => trial.verifies l a b c d e (step_iff.mp z)⟩
    intro l
    obtain ⟨h,s,t,src,dst,done⟩ := trial.existsRun l
    exact ⟨h,s,t,src,dst,step_iff.mpr done⟩

theorem check_bytes (step : Step p r le h saved after old target) (trial : Trial p r) :
    (Lock.enter .getter (some target) = .observed true) ∧
      ∀ i, i < r.arg.getD p.n → peek 2 after le i = oracle p.large p.n le after i := by
  have good := trial.2.2 _ _ _ _ _ _ step
  exact ⟨good.immutable,good.compare⟩

end JsProof.JSCert.Registered.ImmutableCopyCell
