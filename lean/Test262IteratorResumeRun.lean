import Test262IteratorResumePrepare

/-!
Every outer request uses the shared helper resume relation. The work
budget counts transitions between external requests. Its successful
result has a fuel-free derivation and remains the same at larger bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open Iteration.Helper (Reaches Resumed Machine resume resume_iff drive drive_iff)

def closure (outer : Iteration.Record) : Iteration.Helper.Closure (Iteration.Helper.Cell Registers) :=
  ⟨hooks,outer,Symbols.Constant.iterator.id⟩

def keep (out : Iteration.Helper.Stop (Iteration.Helper.Cell Registers)) :
    Iteration.Helper.Segment Registers :=
  let (next,c,t) := out
  (c,save t {(data t) with cursor := some next})

def work (bound : Nat) (outer : Iteration.Record) (inner : Option Iteration.Record)
    (h : Memory) : Option (Iteration.Helper.Segment Registers) := do
  let c ← (data h).cursor
  let out ← drive (closure outer) h ⟨c,inner⟩ bound
  return keep out

theorem work_derivation {bound r inner h out} (ok : work bound r inner h = some out) :
    ∃ c answer n, (data h).cursor = some c ∧ n ≤ bound ∧
      Reaches (closure r) h ⟨c,inner⟩ n answer ∧ out = keep answer := by
  obtain ⟨c,ready,tail⟩ := unpack ok
  obtain ⟨answer,run,eq⟩ := unpack tail
  obtain ⟨n,le,trace⟩ := drive_iff.mp run
  cases eq
  exact ⟨c,answer,n,ready,le,trace,rfl⟩

theorem work_monotone {bound r inner h out more} (ok : work bound r inner h = some out)
    (enough : bound ≤ more) : work more r inner h = some out := by
  obtain ⟨_,_,_,ready,le,trace,rfl⟩ := work_derivation ok
  exact repack ready (repack (trace.run (Nat.le_trans le enough)) rfl)

def machine (r : Iteration.Record) : Machine Registers := ⟨hooks,root,r,work 12 r⟩

def callHelper (s : State) (q : Check) : Option State := do
  guard (helperMatches s.heap q.request)
  let out ← resume (machine s.outer) s.heap q.request
  guard (validated out q.expect)
  return {s with heap := out.2}

def Called (s : State) (q : Check) (z : State) :=
  helperMatches s.heap q.request = true ∧
    ∃ out, Resumed (machine s.outer) s.heap q.request out ∧ Observes out q.expect ∧
      z = {s with heap := out.2}

theorem call_iff {s q z} : callHelper s q = some z ↔ Called s q z := by
  constructor
  · intro ok
    obtain ⟨_,hit,rest⟩ := unpack ok
    obtain ⟨out,res,rest⟩ := unpack rest
    obtain ⟨_,checked,eq⟩ := unpack rest
    cases eq
    exact ⟨guarded hit,out,resume_iff.mp res,validated_iff.mp (guarded checked),rfl⟩
  · rintro ⟨hit,out,res,valid,rfl⟩
    have a : (guard (helperMatches s.heap q.request) : Option Unit) = some () := by
      rw [hit];rfl
    have b : (guard (validated out q.expect) : Option Unit) = some () := by
      rw [validated_iff.mpr valid];rfl
    exact repack a (repack (resume_iff.mpr res) (repack b rfl))

theorem Called.completed {s z e} (ok : Called s ⟨.leave,e⟩ z)
    (ready : s.heap.extra.phase ≠ .executing) : z.heap.extra.phase = .completed := by
  obtain ⟨_,_,ran,_,rfl⟩ := ok
  exact Iteration.Helper.returned_completed ran ready

theorem Called.stable {s z q} (ok : Called s q z) (done : s.heap.extra.phase = .completed) :
    z.heap.extra.phase = .completed ∧ data z.heap = data s.heap := by
  obtain ⟨_,_,ran,_,rfl⟩ := ok
  exact ⟨(Iteration.Helper.completed_stays done ran).1,
    (Iteration.Helper.completed_stays done ran).2.1⟩

def run (s : State) : Observation → Option State
  | .check q => callHelper s q
  | .same x v => do
    guard (decide ((data s.heap).counts.lookup x = some v))
    return s

def Step (s z : State) : Observation → Prop
  | .check q => Called s q z
  | .same x v => (data s.heap).counts.lookup x = some v ∧ z = s

theorem step_iff {s z o} : run s o = some z ↔ Step s z o := by
  cases o with
  | check => exact call_iff
  | same x v =>
    constructor
    · intro ok
      obtain ⟨_,test,eq⟩ := unpack ok
      cases eq
      exact ⟨of_decide_eq_true (guarded test),rfl⟩
    · rintro ⟨yes,rfl⟩
      rw [run,decide_eq_true yes];rfl
end JsProof.Test262.IteratorResume
