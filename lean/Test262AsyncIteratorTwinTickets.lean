import Test262AsyncIteratorTwinPromise

/-!
The two native async-from-sync wrappers share a FIFO task queue and
fresh promise IDs. Keep each suspended wrapper ticket in its own
slot. Resume only its owner, reusing the original adapter suspension
and settlement functions without permitting two requests on one lane.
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

inductive Event where
  | answer (side : Which) (k : Nat)
  | closed (thrown : Async.Value)

abbrev Handler := AsyncIteratorReject.Assertion.Handler (List Nat) Event
abbrev World := AsyncIteratorReject.Assertion.World (List Nat) Event Pool
abbrev Job := AsyncFromSync.Job Handler
def pool (s : World) := s.extra.state
def update (s : World) (next : Pool) : World :=
  {s with extra:={s.extra with state:=next}}
def store (s : World) (side : Which) (a : Lane) := update s ((pool s).commit side a)
def slot (s : World) (side : Which) := (pool s).atSlot side

theorem stored (s : World) (side : Which) (a : Lane) :
    slot (store s side a) side = some a := own _ _ _

theorem retained {side q : Which} (distinct : q ≠ side) (s : World) (a : Lane) :
    slot (store s side a) q = slot s q := other distinct _ _

def owns (s : World) (id : Nat) (side : Which) : Bool :=
  match slot s side with
  | some a => decide (a.waiting = some id)
  | none => false

def owner (s : World) (id : Nat) : Option Which :=
  match owns s id .first,owns s id .second with
  | true,false => some .first
  | false,true => some .second
  | _,_ => none

def park (s : World) (side : Which) (id : Nat) : Option World := do
  guard (decide (s.active = some id))
  let a ← slot s side
  guard (decide (a.waiting = none))
  let t := store {s with active:=none} side {a with waiting:=some id}
  guard (decide (owner t id = some side))
  return t

variable {s t : World} {id src : Nat} {side q : Which}

theorem parked (ok : park s side id = some t) :
    s.active = some id ∧ t.active = none ∧ owner t id = some side ∧
    t.tasks = s.tasks ∧ t.answers = s.answers ∧
    (∃ a, slot s side = some a ∧ a.waiting = none ∧
      slot t side = some {a with waiting:=some id}) ∧
    ∀ i, i ≠ side → slot t i = slot s i := by
  obtain ⟨_,hit,ok⟩ := unpack ok
  obtain ⟨a,found,ok⟩ := unpack ok
  obtain ⟨_,empty,ok⟩ := unpack ok
  obtain ⟨_,unique,ok⟩ := unpack ok
  cases ok
  exact ⟨of_decide_eq_true (guarded hit),rfl,of_decide_eq_true (guarded unique),rfl,rfl,
    ⟨a,found,of_decide_eq_true (guarded empty),stored _ _ _⟩,fun _ neq => retained neq _ _⟩

def release (s : World) (id : Nat) : Option World := do
  guard s.active.isNone
  let side ← owner s id
  let a ← slot s side
  guard (decide (a.waiting = some id))
  return store {s with active:=some id} side {a with waiting:=none}

theorem released (ok : release s id = some t) :
    t.active = some id ∧ t.tasks = s.tasks ∧
      ∃ i a, owner s id = some i ∧ slot s i = some a ∧ a.waiting = some id ∧
        slot t i = some {a with waiting:=none} ∧
        ∀ j, j ≠ i → slot t j = slot s j := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨i,side,ok⟩ := unpack ok
  obtain ⟨a,found,ok⟩ := unpack ok
  obtain ⟨_,owns,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,rfl,i,a,side,found,of_decide_eq_true (guarded owns),stored _ _ _,
    fun _ neq => retained neq _ _⟩

def resume (s : World) (id src : Nat) (wait : AsyncFromSync.Wait) (tail : AsyncFromSync.Step)
    (out : Async.Outcome) : Option World := do
  let t ← release s id
  let u ← t.resume id src wait tail out
  guard u.active.isNone
  return u

theorem resumed {wait tail out} (ok : resume s id src wait tail out = some t) :
    ∃ u, release s id = some u ∧ u.resume id src wait tail out = some t ∧
      u.active = some id ∧ u.tasks = s.tasks ∧ out = wait.outcome src := by
  obtain ⟨u,releasedNow,ok⟩ := unpack ok
  obtain ⟨v,resumedNow,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  refine ⟨u,releasedNow,resumedNow,(released releasedNow).1,(released releasedNow).2.1,?_⟩
  obtain ⟨_,_,resumedNow⟩ := unpack resumedNow
  obtain ⟨_,same,_⟩ := unpack resumedNow
  unfold guard at same
  split at same <;> first | assumption | cases same
end JsProof.Test262.AsyncIteratorTwin
