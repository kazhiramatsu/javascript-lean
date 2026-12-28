import Test262AsyncIteratorTwinTickets

/-!
The method returns a public promise after its first request. Both
instance assertions run before the queue can resume that request.
The saved p binding must refer to the newly allocated public object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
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
open AsyncIteratorCopy (Ready)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn attach unit)
open AsyncIteratorClose (leaving leaveRequest)
open Assignment.Closing (returnKey)

def Lane.withHeap (a : Lane) (h : Memory) := {a with ready:={a.ready with heap:=h}}

def pull (s : World) (side : Which) (a : Lane) (k : Nat) : Option World := do
  guard (decide (k < ArraySearch.limit ∧ a.waiting = none ∧ s.active = none))
  let r := a.ready
  let .sync i fn := r.route | none
  let (done,item,h) ← AsyncIteratorCopy.nextSync r.heap i fn r.promises
  let (id,t) ← (store s side (a.withHeap h)).submit request (AsyncIteratorCopy.plan item done)
  let u ← park t side id
  waitOn u id a.dst (.step (.answer side k))

def inspect (s : World) (side : Which) : Option World := do
  let a ← slot s side
  let b := pool s
  let p ← b.binding
  guard (decide (p = a.id))
  let _ ← a.waiting
  let some (.pending []) := s.tasks.lookup a.dst | none
  examine b.heap (.object p)
  return update s {b with observations:=b.observations ++ [p]}

def launch (side : Which) (s : World) (dst : Nat) (items : List Nat) : Option World := do
  guard (slot s side).isNone
  let (id,h) := (pool s).heap.allocate promise
  let t := update s {pool s with heap:=h,binding:=some id}
  let r ← (AsyncIteratorCopy.Input.array (items.map Cell.scalar) false).start
  let a := Lane.mk id dst r none
  inspect (← pull t side a 0) side

variable {s t : World} {side : Which} {a : Lane} {k : Nat}

theorem looked (ok : inspect s side = some t) :
    ∃ a id, slot s side = some a ∧ (pool s).binding = some a.id ∧ a.waiting = some id ∧
      s.tasks.lookup a.dst = some (.pending []) ∧ examine (pool s).heap (.object a.id) = some () ∧
      (pool t).observations = (pool s).observations ++ [a.id] ∧ t.tasks = s.tasks := by
  obtain ⟨a,found,ok⟩ := unpack ok
  obtain ⟨p,value,ok⟩ := unpack ok
  obtain ⟨_,matchId,ok⟩ := unpack ok
  obtain ⟨id,waiting,ok⟩ := unpack ok
  have eq := of_decide_eq_true (guarded matchId)
  subst p
  split at ok
  · next pending =>
    obtain ⟨u,asserted,ok⟩ := unpack ok
    cases u
    cases ok
    exact ⟨_,_,found,value,waiting,pending,asserted,rfl,rfl⟩
  · cases ok

theorem waiting {id : Nat} {dst : Nat} (ok : waitOn s id dst (.step (.answer side k)) = some t) :
    pool t = pool s ∧ t.active = s.active ∧
      s.tasks.subscribe id (.client id dst (.step (.answer side k))) = some t.tasks := by
  obtain ⟨_,subscribed,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,rfl,subscribed⟩

theorem pulled (ok : pull s side a k = some t) :
    ∃ i fn done item h id u w,
      a.ready.route = .sync i fn ∧
      AsyncIteratorCopy.nextSync a.ready.heap i fn a.ready.promises = some (done,item,h) ∧
      (store s side (a.withHeap h)).submit request (AsyncIteratorCopy.plan item done) =
        some (id,u) ∧ park u side id = some w ∧ owner w id = some side ∧
      waitOn w id a.dst (.step (.answer side k)) = some t ∧ t.active = none := by
  obtain ⟨_,_,ok⟩ := unpack ok
  dsimp only at ok
  split at ok
  · next i fn path =>
    obtain ⟨⟨done,item,h⟩,x,ok⟩ := unpack ok
    obtain ⟨⟨id,u⟩,sent,ok⟩ := unpack ok
    obtain ⟨w,held,ok⟩ := unpack ok
    exact ⟨_,_,_,_,_,_,_,_,path,x,sent,held,(parked held).2.2.1,ok,
      (waiting ok).2.1.trans (parked held).2.1⟩
  · cases ok

theorem launched {dst xs} (ok : launch side s dst xs = some t) :
    ∃ id h r u, (pool s).heap.node id = none ∧ h.node id = some promise ∧
      (AsyncIteratorCopy.Input.array (xs.map Cell.scalar) false).start = some r ∧
      pull (update s {pool s with heap:=h,binding:=some id}) side ⟨id,dst,r,none⟩ 0 = some u ∧
      inspect u side = some t := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨r,started,ok⟩ := unpack ok
  obtain ⟨u,step,ok⟩ := unpack ok
  exact ⟨_,_,r,u,(pool s).heap.allocate_fresh promise,(pool s).heap.node_allocate promise,
    started,step,ok⟩
end JsProof.Test262.AsyncIteratorTwin
