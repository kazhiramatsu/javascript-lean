import Test262AtomicWatchSort

/-!
A projected execution exposes both queue transitions, the memory result on each byte order, and the exact first failure or successful completion of the assertion sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)

def waiters (p : Plan) : List Bool :=
  let a := p.early.map (fun _ => false)
  let b := p.late.map (fun _ => false)
  match p.other with
  | .delayed => a ++ (b ++ [true])
  | _ => true :: (a ++ b)

/-- Project SC memory to the counter, wait reads, and marker. All
    operations on the two wait words are reads. Their order relative
    to the independent marker cannot affect any result. -/
structure Memory (big little : Bool) (p : Plan) (actions : List (Sum Bool Record))
    (h t : Bytes) : Prop where
  poll : Joint (cells big little) actions zeros h
  zero : Clear (cells big little) h
  count : (span big little 2).read h = 4
  start : (span big little 3).read h = 0
  marker : Serial (view big).format (span big little 3)
    (markerLog (view big) p.stores p.observes) h t
  load : probed (view big) p.observes ∈ markerLog (view big) p.stores p.observes
  compared : (view big).format.box (probed (view big) p.observes).reply.result =
    ((view big).word 1).value ↔ p.observes = true
  first : (span big little 0).read t = 0
  second : (span big little 1).read t = 0
  running : (span big little 2).read t = 4
  result : (span big little 3).read t = if p.stores then 1 else 0

theorem memory (ok : Valid p) (big little : Bool)
    (poll : Ready (view big) 4 0 rs) (steps : Weave (waiters p) rs actions) :
    ∃ h t, Memory big little p actions h t := by
  obtain ⟨h,parallel,zero,count,initial⟩ := counted big little poll steps
  obtain ⟨mark,last,read⟩ :=
    marker (view big) (span big little 3) (by cases big <;> rfl) initial ok
  obtain ⟨a,b,c⟩ := preserved big little initial ok
  exact ⟨h,_,parallel,zero,count,initial,mark,read,equality _ _,
    a.trans (zero false),b.trans (zero true),c.trans count,last⟩

structure Complete (big : Bool) (p : Plan) : Prop where
  valid : Valid p
  membership : ∃ u t, Delivery (width big) p fresh u t
  physical : ∀ little, ∃ rs actions h t,
    Ready (view big) 4 0 rs ∧ Weave (waiters p) rs actions ∧ Memory big little p actions h t

theorem complete (big : Bool) (ok : Valid p) : Complete big p := by
  refine ⟨ok,start ok (distinct big) rfl rfl,?_⟩
  intro little
  obtain ⟨rs,poll⟩ := ready big
  have steps := AtomicRetry.load_first (waiters p) rs
  obtain ⟨h,t,log⟩ := memory ok big little poll steps
  exact ⟨_,_,_,_,poll,steps,log⟩

open AtomicBatch (Observation Verdict)

structure Program where
  big : Bool
  expected : List Text
  deriving Repr, Lean.ToExpr, DecidableEq

def result (p : Plan) (mail : List Text) : Observation :=
  if p.stores then
    ⟨if p.observes then .returned else .wrongText,6,mail,[]⟩
  else ⟨.wrongCount p.early.length 3,1,[],mail⟩

inductive Readback (f : Program) (p : Plan) (mail : List Text) : Observation → Prop where
  | count : p.early.length ≠ 3 → Readback f p mail ⟨.wrongCount p.early.length 3,1,[],mail⟩
  | delivered : p.early.length = 3 → Seen mail values →
      Readback f p mail ⟨if compare values f.expected then .returned else .wrongText,6,mail,[]⟩

theorem store_iff (ok : Valid p) : p.stores = true ↔ p.early.length = 3 := by
  rw [ok.count,Plan.stores]
  cases p.late <;> simp only [List.isEmpty_nil,List.isEmpty_cons,Bool.false_eq_true,
    List.cons_ne_nil]

theorem classify (expected : f.expected = reports 3 true) (ok : Valid p)
    (posted : Published p mail) :
    Readback f p mail obs ↔ obs = result p mail := by
  cases commit : p.stores with
  | false =>
    have mismatch : p.early.length ≠ 3 := by
      intro h
      rw [(store_iff ok).mpr h] at commit
      cases commit
    rw [result,commit]
    constructor
    · intro hit
      cases hit with
      | count => rfl
      | delivered h => exact False.elim (mismatch h)
    · rintro rfl
      exact .count mismatch
  | true =>
    have equal := (store_iff ok).mp commit
    have delivered := seen (actual := reports 3 p.observes) ok posted (ok.count.mp equal)
    rw [result,commit]
    constructor
    · intro hit
      cases hit with
      | count h => exact False.elim (h equal)
      | delivered _ got =>
        rw [(seen ok posted (ok.count.mp equal)).mp got,expected,comparison]
        rfl
    · rintro rfl
      have step := Readback.delivered (f := f) equal (delivered.mpr rfl)
      rw [expected,comparison] at step
      exact step

end JsProof.Test262.AtomicWatch
