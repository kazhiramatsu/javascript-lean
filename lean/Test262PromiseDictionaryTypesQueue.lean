import Test262PromiseDictionaryTypesGate
import Test262Reaction
import Test262AsyncPromise

/-!
FIFO implementation of the pinned throwsAsync helper. The helper promise and the dictionary capability are distinct. The bridge, the check and the adoption are separate. A chained callback allocates its helper only after its predecessor fulfills, then adopts that helper from the callback's result promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryTypes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

inductive Task where
  | forward (target unused : Nat)
  | check (id : Nat)
  | adopt (source dest : Nat)
  | call (arg : Argument) (target : Nat)
  | finish (unused : Nat)
  deriving Repr

abbrev Queue := Async.State Task

def typeId : ObjectId := 2
def typeProto : ObjectId := 3
def globalId : ObjectId := 4
def exception : Object := {prototype:=some typeProto}

def realm : Store :=
  ⟨[{},plain,GeneratorMeta.fn 1 "TypeError" 1,
    plain.put (key "constructor") (.data (.object typeId) true false true),
    plain.put (key "TypeError") (.data (.object typeId) true false true)],()⟩

def sameType (h : Store) (e : ObjectId) : Bool :=
  match read h globalId (key "TypeError"),read h e (key "constructor") with
  | some (.object expected),some (.object actual) => expected == actual
  | _,_ => false

structure Invocation where
  arg : Argument
  fault : Cause
  id : ObjectId
  deriving Repr

structure State where
  jobs : Queue := {}
  heap : Store := realm
  raised : List Invocation := []
  checked : List ObjectId := []
  reports : List Async.Outcome := []

def success : Async.Outcome := .fulfilled (.scalar .undef)

def adopt (q : Queue) (source dest : Nat) : Queue :=
  {q with queue:=q.queue ++ [(.adopt source dest,success)]}

def forward (q : Queue) (target unused : Nat) (r : Async.Outcome) : Option Queue := do
  (← q.settle target r).settle unused success

def register (q : Queue) (source : Nat) (make : Nat → Task) : Option Queue :=
  q.alloc.subscribe source (make q.fresh)

def promise (op : Variant) (e : Change) (a : Argument) (s : State) : Option State := do
  let output := s.jobs.fresh
  let jobs := s.jobs.alloc
  let fault ← gate op e a
  let (id,h) := s.heap.allocate exception
  let jobs ← jobs.settle output (.rejected (.object id))
  return {s with jobs,heap:=h,raised:=s.raised ++ [⟨a,fault,id⟩]}

def helper (op : Variant) (e : Change) (a : Argument) (s : State) : Option State := do
  let outer := s.jobs.fresh
  let output := s.jobs.alloc.fresh
  let s ← promise op e a {s with jobs:=s.jobs.alloc}
  let bridge := s.jobs.fresh
  let q ← register s.jobs.alloc output (.forward bridge)
  let checked := q.fresh
  let q ← register q bridge .check
  return {s with jobs:=adopt q checked outer}

def chain : List Argument → Nat → Queue → Option Queue
  | [],prior,q => register q prior .finish
  | a::rest,prior,q => do chain rest q.fresh (← register q prior (.call a))

def launch (p : Program) : Option State := do
  let a::tail := p.args | none
  let s ← helper p.op p.edit a {}
  let q ← chain tail 0 s.jobs
  return {s with jobs:=q}

def dispatch (op : Variant) (e : Change) (s : State) (r : Async.Outcome) :
    Task → Option State
  | .forward target unused => do
    return {s with jobs:=← forward s.jobs target unused r}
  | .adopt source dest => do
    guard (r = success)
    return {s with jobs:=← register s.jobs source (.forward dest)}
  | .check id => do
    let .rejected (.object err) := r | none
    guard (sameType s.heap err)
    return {s with jobs:=← s.jobs.settle id success,checked:=s.checked ++ [err]}
  | .call a dest => do
    guard (r = success)
    let t ← helper op e a s
    return {t with jobs:=adopt t.jobs s.jobs.fresh dest}
  | .finish ignored => do
    let jobs ← s.jobs.settle ignored success
    return {s with jobs,reports:=s.reports ++ [r]}

def engine (p : Program) : Reactions.Engine State (Async.Job Task) :=
  ⟨fun s => s.jobs.queue,
   fun s => {s with jobs:={s.jobs with queue:=s.jobs.queue.tail}},
   fun s job => dispatch p.op p.edit s job.2 job.1⟩

theorem rejected (op : Variant) (e : Change) (a : Argument) (s : State)
    (reason : Cause) (valid : cause op e a = some reason) :
    ∃ t, promise op e a s = some t ∧
      t.jobs.lookup s.jobs.fresh = some (.settled (.rejected (.object s.heap.nodes.length))) ∧
      t.jobs.queue = s.jobs.queue ∧ t.jobs.unhandled = s.jobs.fresh::s.jobs.unhandled ∧
      t.raised = s.raised ++ [Invocation.mk a reason s.heap.nodes.length] ∧
      t.heap = (s.heap.allocate exception).2 := by
  let q := s.jobs
  let fail := Async.Outcome.rejected (.object s.heap.nodes.length)
  let next := q.alloc.notify q.fresh [] fail
  let t := {s with jobs:=next,heap:=(s.heap.allocate exception).2,raised:=s.raised ++ [Invocation.mk a reason s.heap.nodes.length]}
  refine ⟨t,?_,q.alloc.put_here _ _,List.append_nil _,rfl,rfl,rfl⟩
  unfold promise
  rw [gate_correct,valid]
  change (q.alloc.settle q.fresh fail >>= fun jobs =>
    some {t with jobs}) = _
  rw [Async.State.settle_pending q.allocated fail (by rfl)]
  rfl

theorem wrong_constructor (op : Variant) (e : Change) (s : State) (bad : ObjectId)
    (no : sameType s.heap bad = false) (id : Nat) :
    dispatch op e s (.rejected (.object bad)) (.check id) = none := by
  unfold dispatch
  dsimp only
  rw [no]; rfl

theorem cannot_fulfill (op : Variant) (e : Change) (s : State) (v : Async.Value) (id : Nat) :
    dispatch op e s (.fulfilled v) (.check id) = none := rfl
end JsProof.Test262.PromiseDictionaryTypes
