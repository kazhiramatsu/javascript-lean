import FlowAsyncIteratorThisDispatch
import Test262AsyncIteratorThisSequence

/-! Each closed mapper segment consumes its own FIFO. Reporting takes a
separate job once all segments have finished. Joining two groups keeps
one terminal notification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThisComposition
open AsyncIteratorThis
open AsyncIteratorConstruct (Active World Event unit delivered)
open AsyncIteratorConstructComposition (Action ready pull write finish)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def Segment (mode : Bool) (c : Loop) (t : World) :=
  FromSyncComposition.Checked (FromAssertionComposition.handles (ops mode c))
    (launch c) (valid c) 48 initial t

def idleOps : FromAssertionComposition.Ops idle :=
  ⟨fun _ _ => .blocked "idle launch",fun _ _ _ _ => .blocked "idle step",.done (),
    fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ => rfl⟩

def Report : Prop :=
  ∃ t, FromSyncComposition.Checked (FromAssertionComposition.handles idleOps)
    (FromAssertionComposition.start idleOps []) (fun _ => true) 1
      (FromAssertionComposition.initial idle) t ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [[]]

variable {mode : Bool} {c : Loop} {t : World}

theorem segment_iff : Segment mode c t ↔ AsyncIteratorThis.Segment mode c t := by
  unfold Segment
  rw [FromSyncComposition.checked_iff,launch_eq]
  rfl

theorem Segment.each {i x : Nat} {xs : List Nat} (run : Segment mode c t)
    (got : c.values.drop i = x::xs) :
    (t.extra.state.calls.drop i).head? = some [ArrayFrom.index x,ArrayFrom.index i] :=
  (segment_iff.mp run).each got

theorem report_iff : Report ↔ AsyncIteratorThis.Report := by
  constructor
  · rintro ⟨t,⟨s,jobs,path,n⟩,ok⟩
    have ready := (FromSyncComposition.trace_iff.mp path).1
    rw [FromAssertionComposition.start_eq] at ready
    exact ⟨s,t,ready,(path.budget 1).mpr n,ok⟩
  · rintro ⟨s,t,start,done,ok⟩
    obtain ⟨jobs,run,n⟩ := Reactions.Engine.sound done
    rw [← FromAssertionComposition.start_eq idleOps] at start
    exact ⟨t,FromSyncComposition.checked_iff.mpr ⟨s,jobs,start,run,n,rfl⟩,ok⟩

inductive Each (mode : Bool) : List Loop → Prop
  | nil : Each mode []
  | more {x xs t} : Segment mode x t → Each mode xs → Each mode (x :: xs)

theorem Each.append {xs ys : List Loop} (first : Each mode xs) (second : Each mode ys) :
    Each mode (xs ++ ys) := by
  induction first with
  | nil => exact second
  | more here _ ih => exact .more here ih

def Sequence (mode : Bool) (cs : List Loop) := Each mode cs ∧ Report

theorem sequence_iff {cs : List Loop} :
    Sequence mode cs ↔ AsyncIteratorThis.Sequence mode cs := by
  constructor
  · rintro ⟨each,final⟩
    induction each with
    | nil => exact .stop (report_iff.mp final)
    | more run _ ih => exact .more (segment_iff.mp run) ih
  · intro calls
    induction calls with
    | stop done => exact ⟨.nil,report_iff.mpr done⟩
    | more run _ ih => exact ⟨.more (segment_iff.mpr run) ih.1,ih.2⟩

end JsProof.Test262.AsyncIteratorThisComposition
