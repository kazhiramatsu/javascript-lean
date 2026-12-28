import Test262IteratorTraceRealm

/-!
Suspend the caller's phase during a nested helper request. The heap
and all method effects thread through each activation. The grammar
creates an acyclic chain of helpers and never re-enters JavaScript
callbacks while the same helper is live.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

open Iteration.Helper (Machine Resumed resume resume_iff Reaches drive drive_iff phase)

def closure (ops : Hooks Cell) (f : Frame) : Iteration.Helper.Closure Cell :=
  ⟨ops,f.outer,Symbols.Constant.iterator.id⟩

def keep (id : ObjectId) (f : Frame) (out : Iteration.Helper.Stop Cell) :
    Iteration.Helper.Segment Registers :=
  let (next,exit,t) := out
  (exit,setFrame t id {f with cursor := next})

def work (ops : Hooks Cell) (id : ObjectId) (f : Frame)
    (inner : Option Record) (h : Memory) : Option (Iteration.Helper.Segment Registers) := do
  let stop ← drive (closure ops f) h ⟨f.cursor,inner⟩ 12
  return keep id f stop

theorem work_iff {ops id f inner h out} :
    work ops id f inner h = some out ↔
    ∃ n z, n ≤ 12 ∧ Reaches (closure ops f) h ⟨f.cursor,inner⟩ n z ∧ out = keep id f z := by
  constructor
  · intro ok
    obtain ⟨z,ran,eq⟩ := unpack ok
    obtain ⟨n,le,trace⟩ := drive_iff.mp ran
    cases eq
    exact ⟨n,z,le,trace,rfl⟩
  · rintro ⟨_,_,le,trace,rfl⟩
    exact repack (trace.run le) rfl

def machine (ops : Hooks Cell) (id : ObjectId) (f : Frame) : Machine Registers :=
  ⟨ops,root,f.outer,work ops id f⟩

def commit (id : ObjectId) (caller : Phase) (z : Response) (f : Frame) : Response :=
  (z.1,setFrame (phase z.2 caller) id {f with phase := z.2.extra.phase})

def dispatch (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) : Option Response := do
  let f ← (data h).frames.lookup id
  guard (decide (f.outer.iterator < id))
  let reply ← resume (machine ops id f) (phase h f.phase) q
  let saved ← (data reply.2).frames.lookup id
  return commit id h.extra.phase reply saved

def Dispatched (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) (out : Response) :=
  ∃ f reply saved, (data h).frames.lookup id = some f ∧ f.outer.iterator < id ∧
    Resumed (machine ops id f) (phase h f.phase) q reply ∧
    (data reply.2).frames.lookup id = some saved ∧ out = commit id h.extra.phase reply saved

theorem dispatch_iff {ops h id q out} :
    dispatch ops h id q = some out ↔ Dispatched ops h id q out := by
  constructor
  · intro ok
    obtain ⟨f,a,rest⟩ := unpack ok
    obtain ⟨_,b,rest⟩ := unpack rest
    obtain ⟨z,c,rest⟩ := unpack rest
    obtain ⟨g,d,eq⟩ := unpack rest
    cases eq
    exact ⟨f,z,g,a,of_decide_eq_true (guarded b),resume_iff.mp c,d,rfl⟩
  · rintro ⟨f,z,g,a,b,c,d,rfl⟩
    have yes : (guard (decide (f.outer.iterator < id)) : Option Unit) = some () := by
      rw [decide_eq_true b];rfl
    exact repack a (repack yes (repack (resume_iff.mpr c) (repack d rfl)))

theorem commit_phase (i caller reply f) :
    (commit i caller reply f).2.extra.phase = caller ∧
    (data (commit i caller reply f).2).frames.lookup i = some {f with phase := reply.2.extra.phase} := by
  refine ⟨rfl,?_⟩
  change ((i,{f with phase := reply.2.extra.phase})::(data reply.2).frames).lookup i = _
  rw [List.lookup_cons]
  have same : (i == i) = true := Nat.beq_refl i
  rw [same]

theorem restored {ops h i q out} (ok : Dispatched ops h i q out) :
    out.2.extra.phase = h.extra.phase := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok
  exact (commit_phase _ _ _ _).1

theorem complete_after_return {ops h i out f}
    (ok : Dispatched ops h i .leave out) (loaded : (data h).frames.lookup i = some f)
    (available : f.phase ≠ .executing) :
    ∃ saved, (data out.2).frames.lookup i = some saved ∧ saved.phase = .completed := by
  obtain ⟨other,reply,saved,get,_,ran,_,rfl⟩ := ok
  cases Option.some.inj (loaded.symm.trans get)
  exact ⟨_,(commit_phase _ _ _ _).2,Iteration.Helper.returned_completed ran available⟩

theorem completed_stays {ops h i q out f}
    (ok : Dispatched ops h i q out) (loaded : (data h).frames.lookup i = some f)
    (closed : f.phase = .completed) :
    (data out.2).locals = (data h).locals ∧
    ∃ k, out.1 = .normal (.object k) ∧ h.node k = none := by
  obtain ⟨other,reply,saved,get,_,ran,_,rfl⟩ := ok
  cases Option.some.inj (loaded.symm.trans get)
  obtain ⟨_,eq,k,exit,fresh⟩ := Iteration.Helper.completed_stays closed ran
  refine ⟨?_,k,exit,fresh.1⟩
  change reply.2.extra.data.locals = (phase h f.phase).extra.data.locals
  rw [eq]
end JsProof.Test262.IteratorTrace
