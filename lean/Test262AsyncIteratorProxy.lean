import Test262AsyncIteratorProxyReset

/-!
Two serial Array.fromAsync calls in one asyncTest. The visible cut
between them consists of a quiescent queue, one first assertion, the
complete post-splice log, and no notification to the host yet.
Neither sealed callback can access the abandoned result or promises.
The second segment must use the object left by the first segment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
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
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)

open AsyncIteratorCopy (World Ready Handler ClientState delivered success listen submit
  withHeap nextSync convert awaitValue start settled settlement)

def Program.both (p : Program) : Bool :=
  p.array.verify true && p.arrayLike.verify false

def Passed (p : Program) : Prop :=
  Checked p.array true ∧ Checked p.arrayLike false

theorem check_iff {p : Program} : p.both = true ↔ Passed p := by
  rw [Program.both,Bool.and_eq_true,verify_iff,verify_iff]
  exact Iff.rfl

variable {p : Program}

theorem assertions (ok : Passed p) :
    ∃ left right, Finished p.array left ∧ Finished p.arrayLike right ∧
      left.tasks.queue = [] ∧ left.tasks.unhandled = [] ∧ left.extra.calls = [] ∧
      ArrayContents left.extra.ready.heap logId (p.array.events.map Datum.text) ∧
      right.tasks.queue = [] ∧ right.tasks.unhandled = [] ∧ right.extra.calls = [[]] ∧
      ArrayContents right.extra.ready.heap logId (p.arrayLike.events.map Datum.text) := by
  obtain ⟨⟨a,z,first,_⟩,⟨b,t,last,_⟩⟩ := ok
  obtain ⟨q,no,_,reports,_,_,events⟩ := first.outcome
  obtain ⟨r,none,_,done,_,_,log⟩ := last.outcome
  rw [a] at reports
  rw [b] at done
  exact ⟨z,t,first,last,q,no,reports,events,r,none,done,log⟩

theorem splice_then_route (ok : Passed p) :
    ∃ z h i work log v s c r t, Finished p.array z ∧
      ArrayUpdate.Executes edit z.extra.ready.heap clear (.normal (.object i),h) work ∧
      h.node logId = some log ∧ log = freshLog ∧
      p.arrayLike.prepare = some (c,r) ∧ p.arrayLike.input.evaluate = some (v,s) ∧
      AsyncIteratorCopy.route v (s.heap.setNode logId log) = some (r.route,t) ∧
      build t (ArrayFrom.args r.route.size) p.arrayLike.banner = some (c,r.heap) := by
  obtain ⟨⟨_,z,first,post⟩,⟨_,w,last,_⟩⟩ := ok
  obtain ⟨h,clearOk⟩ := post rfl
  obtain ⟨empty,i,work,execution⟩ := cleared clearOk
  obtain ⟨c,init,_,started,_⟩ := last
  obtain ⟨r,_,ready,_⟩ := launch_order started
  obtain ⟨v,s,t,input,route,make,_⟩ := initialized ready
  exact ⟨z,h,i,work,freshLog,v,s,c,r,t,first,execution,empty,rfl,ready,input,route,make⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩
end JsProof.Test262.AsyncIteratorProxy
