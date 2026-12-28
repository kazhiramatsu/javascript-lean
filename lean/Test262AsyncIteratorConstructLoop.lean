import Test262AsyncIteratorConstructFinish

/-!
Each transition performs either the next operation or the final
length write. Synchronous next results pass through the shared
adapter. A direct promise of a result object is unwrapped before
reading done, and if done the value accessor is never consulted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

def fromResult (h : Memory) (id : Nat) : Option (Bool × Item) := do
  let .primitive (.flag done) ← Indexed.read h id doneKey | none
  let x ← Indexed.read h id valueKey
  return (done,← AsyncIteratorCopy.convert [] x)

def sync (s : World) (dst k : Nat) (x : Item) (done : Bool) :=
  submit s dst (.answer k) request (AsyncIteratorCopy.plan x done)

def pull (s : World) (a : Active) (dst k : Nat) : Option World := do
  match a.path with
  | .ordinary (.indexed i n) ps =>
    if k < n then
      let x ← Indexed.read a.heap i (indexKey k)
      let item ← AsyncIteratorCopy.convert ps x
      ready s dst (.element k) (.fulfilled item.value.value)
    else finish s a dst k
  | .ordinary (.sync i fn) ps =>
    guard (decide (k < ArraySearch.limit))
    let (done,x,h) ← AsyncIteratorCopy.nextSync a.heap i fn ps
    sync (active s a h) dst k x done
  | .named async n =>
    let (id,h) ← advance a.heap k n
    let t := active s a h
    if async then ready t dst (.promise k id) (AsyncIteratorClose.result id)
    else
      let (done,item) ← fromResult h id
      sync t dst k item done

def write (s : World) (a : Active) (dst k : Nat) (v : V) : Option World := do
  let (status,h) ← a.builder.define a.heap a.target k v
  let t := active s a h
  match status with
  | .normal () => pull t {a with heap:=h} dst (k+1)
  | .typeError => close t {a with heap:=h} dst
  | _ => none

def receive (s : World) (a : Active) (dst k id : Nat) (out : Async.Outcome) :
    Option World := do
  guard (decide (out = AsyncIteratorClose.result id))
  let .primitive (.flag done) ← Indexed.read a.heap id doneKey | none
  if done then finish s a dst k
  else write s a dst k (← Indexed.read a.heap id valueKey)

def answer (s : World) (a : Active) (src dst k : Nat) (out : Async.Outcome) :
    Option World := do
  let .item v done ← s.answer src out | none
  if done then return ← finish s a dst k
  let .scalar d := v.value | none
  write s a dst k (.primitive d)

def disjoint (s : World) (id : Nat) :=
  {s with tasks:={s.tasks with fresh:=max s.tasks.fresh (3*id+3)}}

def launch (b : Builder) (s : World) (dst : Nat) (x : Input) : Option World := do
  let a ← setup b x s.extra.state.calls
  pull (store (disjoint s dst) a) a dst 0

variable {a : Active} {s t : World} {dst k : Nat}

theorem in_order {v h}
    (built : a.builder.define a.heap a.target k v = some (.normal (),h)) :
    write s a dst k v = pull (active s a h) {a with heap:=h} dst (k+1) := by
  unfold write;rw [built];rfl

theorem closes_on_failure {v h}
    (bad : a.builder.define a.heap a.target k v = some (.typeError,h)) :
    write s a dst k v = close (active s a h) {a with heap:=h} dst := by
  unfold write;rw [bad];rfl

theorem async_done {id} (done : Indexed.read a.heap id doneKey = some (flag true)) :
    receive s a dst k id (AsyncIteratorClose.result id) = finish s a dst k := by
  have passed : (guard (decide (AsyncIteratorClose.result id = AsyncIteratorClose.result id) = true) :
      Option Unit) = some () := by rw [decide_eq_true rfl];rfl
  unfold receive;rw [passed,done];rfl

theorem sync_done {id out v} (hit : s.answer id out = some (.item v true)) :
    answer s a id dst k out = finish s a dst k := by
  unfold answer;rw [hit];rfl

theorem same_frame {out} (ok : settle s dst out = some t) :
    t.extra = s.extra := by
  obtain ⟨u,made,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  cases rest
  obtain ⟨_,_,made⟩ := unpack made
  cases made;rfl

theorem unchanged (ok : finish s a dst k = some t) :
    t.extra.state.closes = s.extra.state.closes ∧
    ∃ h, t.extra.state.current = some {a with heap:=h,exhausted:=true} := by
  obtain ⟨⟨status,h⟩,_,ok⟩ := unpack ok
  have direct : ∀ out, settle (complete s a h) dst out = some t →
      t.extra.state.closes = s.extra.state.closes ∧
      ∃ u, t.extra.state.current = some {a with heap:=u,exhausted:=true} := by
    intro out eq;rw [same_frame eq];exact ⟨rfl,h,rfl⟩
  cases status with
  | normal u =>
    cases u
    obtain ⟨v,_,ok⟩ := unpack ok
    cases v with
    | primitive d =>
      cases d with
      | undef => exact direct (delivered dst) ok
      | _ => cases ok
    | _ => cases ok
  | typeError => exact direct (failed dst) ok
  | throwValue v =>
    cases v with
    | object i =>
      obtain ⟨_,_,ok⟩ := unpack ok
      exact direct (.rejected (.testError i)) ok
    | _ => cases ok
end JsProof.Test262.AsyncIteratorConstruct
