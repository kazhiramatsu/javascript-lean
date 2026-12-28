import Test262AsyncIteratorProxyLoop

/-!
Reactions consume the saved iterator answer or the awaited indexed
value, then resume at the next property. The first comparison ends
at a cut point where the assertion continuation can splice the log.
Only the last continuation dispatches asyncTest completion.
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

def Trial.check (p : Trial) (s : World) : Bool :=
  checkArray s.extra.ready.heap logId (p.events.map Datum.text)

def handle (c : Context) (p : Trial) : AsyncFromSync.Client Handler ClientState :=
    fun s src dst action outcome => do
  match action with
  | .next k =>
    guard (dst = 0)
    let .item x done ← s.answer src outcome | none
    if done then finish c s k
    else
      let .scalar d := x.value | none
      write c s k d
  | .element k =>
    guard (dst = 0)
    let .fulfilled (.scalar d) := outcome | none
    write c s k d
  | .compare =>
    guard (src = 0 ∧ dst = 1 ∧ outcome = delivered)
    guard (!s.extra.compared && p.check s)
    let u := {s with extra:={s.extra with compared:=true}}
    u.settle dst success
  | .notify =>
    guard (src = 1 ∧ outcome = success ∧ p.reset = false)
    let u := {s with extra:={s.extra with calls:=s.extra.calls ++ [[]]}}
    u.settle dst success

def register (s : World) (reset : Bool) : Option World := do
  let suspended ← listen s 0 1 .compare
  if reset then return suspended
  let (_,world) ← suspended.link 1 .notify
  return world

def Trial.launch (p : Trial) : Option (Context × World) := do
  let (c,r) ← p.prepare
  let first ← pull c (start r) 0
  return (c,← register first p.reset)

theorem launch_order {p : Trial} {c s} (ok : p.launch = some (c,s)) :
    ∃ r t, p.prepare = some (c,r) ∧ pull c (start r) 0 = some t ∧ register t p.reset = some s := by
  obtain ⟨⟨o,r⟩,prepared,ok⟩ := unpack ok
  obtain ⟨t,first,ok⟩ := unpack ok
  obtain ⟨_,suspended,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,prepared,first,suspended⟩

def Trial.engine (p : Trial) (c : Context) := AsyncFromSync.engine (handle c p)

def notifications (reset : Bool) : List (List Async.Value) :=
  if reset then [] else [[]]

def Trial.valid (p : Trial) (s : World) : Bool :=
  s.active.isNone && !s.extra.ready.heap.extra.bad && s.tasks.unhandled.isEmpty &&
    s.extra.compared && decide (s.extra.calls = notifications p.reset) &&
    settled s 0 delivered && settled s 1 success && p.check s

def Trial.run (p : Trial) : Option World := do
  let (c,s) ← p.launch
  let t ← (p.engine c).run s 80
  guard (p.valid t)
  return t

def Finished (p : Trial) (t : World) : Prop :=
  ∃ c s jobs, p.launch = some (c,s) ∧ Reactions.Runs (p.engine c) s jobs t ∧
    jobs.length ≤ 80 ∧ p.valid t = true

variable {p : Trial} {z h : World}

theorem run_iff : p.run = some z ↔ Finished p z := by
  constructor
  · intro ok
    obtain ⟨⟨c,s⟩,made,ok⟩ := unpack ok
    obtain ⟨t,run,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    obtain ⟨js,ran,bound⟩ := Reactions.Engine.sound run
    exact ⟨c,s,js,made,ran,bound,guarded valid⟩
  · rintro ⟨c,s,js,made,ran,bound,ok⟩
    have run : (p.engine c).run s 80 = some z := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack run (repack (x:=()) ?_ rfl))
    rw [ok];rfl

theorem Finished.unique (a : Finished p h) (b : Finished p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Finished.outcome (proof : Finished p z) :
    z.tasks.queue = [] ∧ z.tasks.unhandled = [] ∧ z.extra.compared = true ∧
    z.extra.calls = notifications p.reset ∧ z.tasks.lookup 0 = some (.settled delivered) ∧
    z.tasks.lookup 1 = some (.settled success) ∧
    ArrayContents z.extra.ready.heap logId (p.events.map Datum.text) := by
  obtain ⟨c,s,js,_,ran,_,v⟩ := proof
  unfold Trial.valid at v
  repeat rw [Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨_,empty⟩,compared⟩,calls⟩,result⟩,listener⟩,ok⟩ := v
  have noError : z.tasks.unhandled = [] := by
    cases e : z.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,noError,compared,of_decide_eq_true calls,
    settlement result,settlement listener,confirmed ok⟩
end JsProof.Test262.AsyncIteratorProxy
