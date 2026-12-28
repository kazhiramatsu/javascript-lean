import Test262IteratorFindRealm

/-!
Use the shared ArrayCallback visitor. It captures length once,
then performs Get on the current heap for every index, without a Has
test. This matters when an earlier splice removes the last slot.
Record the three actual arguments also for a parameterless callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall)
open IteratorCells.Id (source control global mapFn)
open IteratorCells (plain literal realm bad)
open IteratorMutate (setValue put)
open ArrayCallback (Invocation Trail)


def convert (h : Memory) (v : V) : Option (Outcome State ArraySearch.Offset) :=
  match v with
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | .symbol _ => some (.typeError,h)
  | _ => none

def record (h : Memory) (args : List V) : Option Memory := do
  let (i,t) := h.allocate (ArrayCallback.argumentRecord IteratorCells.Id.root args)
  Append.push t control [.object i]

def invoke (strict : Bool) (task : Task) (h : Memory)
    (fn : Invocation) : Option (Outcome State V) := do
  guard (decide (fn.callback = .object mapFn))
  let [x,k,.object owner] := fn.args | none
  guard (decide (owner = source))
  let (self,t) ← ArrayCallback.bindThis IteratorCells.box global strict h fn.thisArg
  match task with
  | .arguments .. => return (.normal .undef,← record t fn.args)
  | .edit _ action .. => return (.normal .undef,← edit t action x)
  | .receiver .. => return (.normal .undef,← setValue t global resultKey self)
  | .empty .. => return (.normal (flag true),← setValue t global calledKey (flag true))
  | .maximum .. => return (.normal (flag true),← Append.push t control [k])
  | .failed .. => return IteratorCells.thrown t
  | _ => none

def ops (strict : Bool) (task : Task) : ArrayCallback.Ops State where
  base := ArraySearch.ordinary IteratorCells.invoke IteratorCells.box convert
  callable _ value := decide (value = .object mapFn)
  invoke := invoke strict task
  allocate _ _ _ := none
  create _ _ _ _ := none

def Case.run (c : Case) (strict : Bool) :=
  ArrayCallback.run (ops strict c.task) c.task.initial c.request 10

theorem method (m : Method) : m.op.folds = false ∧ m.op.probe = .includes ∧
    ∀ n, m.op.allocation n = none := by
  cases m <;> exact ⟨rfl,rfl,fun _ => rfl⟩

theorem direct_read {q : ArrayCallback.Loop State} {m : Method}
    (find : q.method = m.op) (h : Memory) (i : Nat) :
    q.probe h i = ArraySearch.read q.ops.base h q.receiver (indexKey i) :=
  ArrayCallback.find_get (find ▸ (method m).2.1)

theorem arguments {q : ArrayCallback.Loop State} {m : Method}
    (find : q.method = m.op) (s : ArrayCallback.Progress) (i : Nat) (x : V) :
    q.callFor s i x = some ⟨q.request.callback,q.request.extra.getD .undef,
      [x,ArrayFrom.index i,.object q.receiver]⟩ :=
  ArrayCallback.ordinary_call (find ▸ (method m).1)

theorem logged {q : ArrayCallback.Loop State} {m : Method} {s p h out event}
    {call : Invocation} (find : q.method = m.op)
    (visits : ArrayCallback.Visits q h s p out) (mem : event ∈ out.events)
    (called : event.call = some call) : ∃ x, call.args = [x,ArrayFrom.index event.index,
      .object q.receiver] := by
  obtain ⟨_,_,x,_,args,_⟩ := visits.arguments mem called
  have exactCall := ArrayCallback.arguments_iff.mpr args
  cases Option.some.inj (exactCall.symm.trans (arguments find _ event.index x))
  exact ⟨_,rfl⟩

theorem nocallable (arg : Invalid) (strict : Bool) (h : Memory) :
    (ops strict (.invalid arg)).callable h arg.value = false := by
  cases arg <;> rfl

theorem fails_length (h : Memory) (id : SymbolId) :
    convert h (.symbol id) = some (.typeError,h) := rfl

set_option exponentiation.threshold 4096 in
theorem highest :
    let len := ArraySearch.toLength (ArraySearch.truncate (.ofBits 0x7fefffffffffffff))
    len = 9007199254740991 ∧
    (Method.findLast.op.window len).index 0 = 9007199254740990 ∧
    (Method.findLastIndex.op.window len).index 0 = 9007199254740990 := ⟨rfl,rfl,rfl⟩

theorem receiver {strict : Bool} {task h k x self out}
    (ok : invoke strict task h ⟨.object mapFn,self,[x,k,.object source]⟩ = some out) :
    ∃ actual t, ArrayCallback.BindsThis IteratorCells.box global h strict self actual t := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,hit,_⟩ := unpack rest
  exact ⟨_,_,ArrayCallback.bindThis_iff.mp hit⟩
end JsProof.Test262.IteratorFind
