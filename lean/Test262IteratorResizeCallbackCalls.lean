import Test262IteratorResizeCallbackProbe

/-!
CollectValuesAndResize appends before resizing. Its BigInt path
converts the logged value to Number, leaving the callback argument
itself unchanged. The returned predicate or mapper value comes from
the parsed wrapper. The fold path admits the accumulator only in the
first position of the four-argument invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

def normalize : V → Option Datum
  | .primitive .undef => some .undef
  | x => (observed x).map Datum.number

theorem normalized (big : Bool) (n : Nat) :
    normalize (emitted big n) = some (.number (.ofNat n)) := by cases big <;> rfl

def Handler.cell (f : Handler) (args : List V) : Option V :=
  match f.fold,args with
  | false,[x,_,.object i] | true,[_,x,_,.object i] => if i = owner then some x else none
  | _,_ => none

def Reply.value (big : Bool) : Reply → V → V
  | .typedZero,_ => emitted big 0
  | .success,_ | .bufferFold,_ => .primitive (.flag true)
  | .negative,_ => .primitive (.flag false)
  | .same,v => v

-- Project just the prototype edges and constructor data read by the
-- two OrdinaryHasInstance tests. A derived constructor inserts one
-- more prototype into the chain. The receiver, not the current cell,
-- selects the return type even after shrinking the viewed buffer.
def shape (e : Element) (derived : Bool) : GeneratorMeta.World :=
  let parent := match e with
    | .bigInt64 => 1
    | .bigUint64 => 2
    | _ => 3
  let ctor (t : Nat) : Object :=
    {properties:=[(key "prototype",.data (.object t) false false false)]}
  let proto : Object := {prototype:=some 0}
  let nodes : List Object := [{},proto,proto,proto,ctor 1,ctor 2,
    {prototype:=some parent},{prototype:=some (if derived then 6 else parent)}]
  {helpers:=.plain, heap:=⟨nodes,()⟩,slots:=[(4,.ctor),(5,.ctor),(7,.plain)],
   vars:=[("BigInt64Array",.object 4),("BigUint64Array",.object 5)]}

def zeroOf (e : Element) (derived : Bool) : Option V := do
  let h := shape e derived
  let .object i ← h.read "BigInt64Array" | none
  if ← h.instanceTest (.object 7) i then return emitted true 0
  let .object j ← h.read "BigUint64Array" | none
  return emitted (← h.instanceTest (.object 7) j) 0

set_option maxHeartbeats 800000 in
theorem typed_zero (e : Element) (derived : Bool) (cell : V) :
    zeroOf e derived = some (Reply.typedZero.value (format e).big cell) := by
  cases e <;> cases derived <;> rfl

def State.push (s : State) (u : Change) (v : Datum) : State :=
  let log := v::s.logRev
  ⟨s.resized || decide (log.length = u.after),log⟩

def State.due (s : State) (u : Change) : Prop :=
  s.resized = false ∧ s.logRev.length + 1 = u.after

theorem when_changed (s : State) (u : Change) (v : Datum) :
    (s.push u v).resized = true ∧ s.resized = false ↔ s.due u := by
  cases bit : s.resized with
  | false =>
    simp only [State.push,State.due,bit,List.length_cons,Bool.false_or,decide_eq_true_eq,
      true_and,and_true]
  | true =>
    simp only [State.due,bit,Bool.true_eq_false,and_false,false_and]

def initial : Memory := ⟨IteratorResize.heap.nodes ++ [({} : Object)],{}⟩
def callbackId := IteratorResize.heap.nodes.length
def handle (big : Bool) (f : Handler) (u : Change) (h : Memory) (arg : Invocation) :
    Option (Outcome State V) := do
  guard (decide (arg.callback = .object callbackId))
  let cell ← f.cell arg.args
  let datum ← normalize cell
  return (.normal (f.answer.value big cell),{h with extra:=h.extra.push u datum})

theorem handled {big f u h arg out} (ok : handle big f u h arg = some out) :
    ∃ cell datum, arg.callback = .object callbackId ∧ f.cell arg.args = some cell ∧
      normalize cell = some datum ∧ out = (.normal (f.answer.value big cell),
      {h with extra:=h.extra.push u datum}) := by
  obtain ⟨_,cb,rest⟩ := unpack ok
  obtain ⟨_,read,rest⟩ := unpack rest
  obtain ⟨_,normalized,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,of_decide_eq_true (guarded cb),read,normalized,rfl⟩

def species : ArraySpecies.Ops State where
  current := 0
  isArray h i := if i = owner then some (.normal false,h) else none
  get _ _ _ := none
  kind _ _ := .other
  fresh h n := ArrayFrom.arrayTarget IteratorIndexed.arrayProto h (some n)
  construct _ _ _ := none

theorem allocated (h : Memory) (n : Nat) :
    ArraySpecies.create species h owner n =
      ArrayFrom.arrayTarget IteratorIndexed.arrayProto h (some n) :=
  ArraySpecies.non_array (t:=h) (ops:=species) (by change (if owner = owner then some _ else none) = _;rw [ite_eq_left rfl]) n

def operations (p : Plan) (big : Bool)
    (action : Memory → Invocation → Option (Outcome State V)) : ArrayCallback.Ops State where
  base := base p big
  callable _ v := decide (v = .object callbackId)
  invoke := action
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine

def Case.plan (c : Case) : Plan := ⟨written 4,c.view.region,some c.change⟩

def Case.ops (c : Case) (big : Bool) :=
  operations c.plan big (handle big c.handler c.change)

def Case.request (c : Case) : ArrayCallback.Request :=
  ⟨c.method,.object owner,.object callbackId,c.seed.map (fun s => .primitive (.text s))⟩

def Case.run (c : Case) (big : Bool) :=
  ArrayCallback.run (c.ops big) initial c.request 4
end JsProof.Test262.IteratorResizeCallback
