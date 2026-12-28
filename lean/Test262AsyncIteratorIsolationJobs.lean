import Test262AsyncIteratorIsolationSelect

/-!
Reuse the exact indexed transfer and notification steps. The
comparison happens while the mutation is active. The restoration
happens before the async test promise is fulfilled.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

open AsyncIteratorCopy (withHeap)

def restore (p : Program) (s : World) (src dst : Nat) (out : Async.Outcome) : Option World := do
  guard (decide (src = 0 ∧ dst = 1 ∧ out = delivered))
  guard (!s.extra.compared && check s p.result && untouched p.site s.extra.ready.heap)
  let h ← p.site.restore s.extra.ready.heap
  let t := withHeap s h
  let t := {t with extra:={t.extra with compared:=true}}
  t.settle dst success

theorem restored {p s src dst out t} (ok : restore p s src dst out = some t) :
    src = 0 ∧ dst = 1 ∧ out = delivered ∧ check s p.result = true ∧
    untouched p.site s.extra.ready.heap = true ∧
    p.site.restore s.extra.ready.heap = some t.extra.ready.heap ∧
    t.extra.compared = true ∧ t.extra.calls = s.extra.calls ∧
    s.tasks.settle 1 success = some t.tasks := by
  obtain ⟨_,received,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨h,wrote,ok⟩ := unpack ok
  obtain ⟨_,settled,ok⟩ := unpack ok
  cases ok
  obtain ⟨src,dst,yes⟩ := of_decide_eq_true (guarded received)
  have checked := guarded valid
  repeat rw [Bool.and_eq_true] at checked
  subst dst
  exact ⟨src,rfl,yes,checked.1.2,checked.2,wrote,rfl,rfl,settled⟩

def handle (p : Program) : AsyncFromSync.Client Handler AsyncIteratorCopy.ClientState :=
    fun s src dst action out =>
  match action with
  | .compare => restore p s src dst out
  | .next _ => none
  | _ => AsyncIteratorCopy.handle p.result s src dst action out

def Program.launch (p : Program) : Option World := do
  let first ← AsyncIteratorCopy.pull (start (← p.prepare)) 0
  let suspended ← listen first 0 1 .compare
  let (_,world) ← suspended.link 1 .notify
  return world

def Program.engine (p : Program) := AsyncFromSync.engine (handle p)

theorem launched {p : Program} {s} (ok : p.launch = some s) :
    ∃ r t u id, p.prepare = some r ∧ AsyncIteratorCopy.pull (start r) 0 = some t ∧
      listen t 0 1 .compare = some u ∧ u.link 1 .notify = some (id,s) := by
  obtain ⟨r,setup,ok⟩ := unpack ok
  obtain ⟨t,pulled,ok⟩ := unpack ok
  obtain ⟨u,wait,ok⟩ := unpack ok
  obtain ⟨⟨id,w⟩,notify,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,_,_,setup,pulled,wait,notify⟩
end JsProof.Test262.AsyncIteratorIsolation
