import Test262TypedCallbackChangeTape

/-!
Execute a closed callback with an explicit edit sequence. The typed
read at the next index consumes the history of completed invocations.
The source buffer is separate from the map target and filter kept list.
A reduction without a seed has a first read but no first callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)


structure Journal where
  steps : List Step := []
  calls : Nat := 0
  writes : Column := []

abbrev Memory := Heap Journal
def initial : Memory := {extra:={}}

abbrev Body := Nat → Nat → Datum → Option (List Step × Datum)

structure Task where
  family : Family
  via : Bool
  cells : Column
  method : Method
  extra : Option V
  body : Body
  expected : Option V := none
  count : Option Nat := none
  post : List Step := []

def Task.sample (q : Task) : Sample := ⟨q.family,q.via,false,false,q.cells⟩

def Task.get (q : Task) (h : Memory) (i : Nat) : Option V := do
  let state ← replay (image q.sample) h.extra.steps
  fetch state i

def arguments (method : Method) (args : List V) : Option (Datum × Nat) := do
  let visible := if method.folds then args.tail else args
  let [.primitive x, .primitive index, .object id] := visible | none
  guard (decide (id = targetId))
  let .ofNat i ← ByteConversions.integer index | none
  guard (decide (index = .number (.ofNat i)))
  return (x,i)

def Journal.push (j : Journal) (i : Nat) (x : Datum) (ys : List Step) : Journal :=
  {j with steps:=j.steps ++ (.read i x :: ys),calls:=j.calls+1}

def Task.invoke (q : Task) (h : Memory) (call : Invocation) : Option (Outcome Journal V) := do
  guard (decide (call.callback = .object callbackId ∧ call.thisArg = .undef))
  let (x,i) ← arguments q.method call.args
  let (actions,r) ← q.body h.extra.calls i x
  return (.normal (.primitive r),{h with extra:=h.extra.push i x actions})

def Task.emit (q : Task) (h : Memory) (i : Nat) (v : V) : Option (Outcome Journal Unit) := do
  guard (decide (i = h.extra.writes.length))
  let .primitive d := v | none
  let .normal x ← TypedArrayWrite.scalar (decide (q.family = .big)) d | none
  return (.normal (),{h with extra:={h.extra with writes:=x::h.extra.writes}})

def Task.machine (q : Task) : TypedArrays.Callback.Plan Journal where
  hooks := ⟨q.get,q.invoke,q.emit⟩
  method := q.method
  receiver := targetId
  callback := callbackId
  extra := q.extra
  length := q.cells.length
  sink := sinkId

def Task.destination (q : Task) (out : Trail Journal) : Option Target := do
  let .normal x := out.result | none
  let values := out.heap.extra.writes.reverse
  match q.method with
  | .map =>
    guard (decide (x = .object sinkId ∧ values.length = q.cells.length))
    return .before values
  | .filter =>
    guard (decide (x = .object sinkId ∧ values.length ≤ q.cells.length))
    return .after values
  | _ =>
    guard values.isEmpty
    return .none

def Task.finish (q : Task) (out : Trail Journal) :=
  replay (image q.sample) (out.heap.extra.steps ++ q.post)

def matching (wanted : Option V) (actual : Objects.Completion V) (count : Option Nat) (calls : Nat) :=
  match actual with
  | .normal v => decide (wanted.getD v = v ∧ count.getD calls = calls)
  | _ => false

def Task.run (q : Task) := q.machine.run initial

def Task.check (q : Task) := Id.run do
  let some out := q.run | return false
  let some dest := q.destination out | return false
  return decide (q.family ≠ .all ∧ q.cells.length ≤ Arrays.maxLength) &&
    q.sample.check && matching q.expected out.result q.count out.heap.extra.calls &&
    dest.checked q.family && (q.finish out).isSome

def Bound (q : Task) (mode : Bool) (call : Invocation) (h : Memory) (out : Outcome Journal V) :=
  call.callback = .object callbackId ∧ call.thisArg = .undef ∧
    ArrayCallback.BindsThis (fun _ _ => none) TypedCallback.globalId h mode
      call.thisArg (TypedCallback.Val.implicitThis.run mode) h ∧
    ∃ x i actions r, arguments q.method call.args = some (x,i) ∧
      q.body h.extra.calls i x = some (actions,r) ∧
      out = (.normal (.primitive r),{h with extra:=h.extra.push i x actions})

theorem bound {q : Task} {call : Invocation} {h : Memory} {out : Outcome Journal V}
    (issued : q.invoke h call = some out) (mode : Bool) : Bound q mode call h out := by
  obtain ⟨_,name,rest⟩ := unpack issued
  obtain ⟨⟨x,i⟩,args,rest⟩ := unpack rest
  obtain ⟨⟨actions,r⟩,body,done⟩ := unpack rest
  cases done
  obtain ⟨target,receiver⟩ := of_decide_eq_true (guarded name)
  refine ⟨target,receiver,?_,x,i,actions,r,args,body,rfl⟩
  rw [receiver]
  cases mode
  · exact .undef
  · exact .exactValue
end JsProof.Test262.TypedCallbackChange
