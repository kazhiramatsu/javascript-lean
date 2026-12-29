import Test262TypedInputCellsRead

/-!
Compute reads, hooks and primitive conversions with the original receiver.
Each successful Set records the raw primitive and its consecutive target
index. Later interpretation supplies the element width and endian choice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)

inductive Event where
  | openIt | advance | getter | exotic | valueOf | toString
  deriving Repr, Lean.ToExpr, DecidableEq

structure Place where
  target : ObjectId
  block : ObjectId
  count : Nat
  deriving DecidableEq

def Place.view (p : Place) (e : Element) : Witness :=
  ⟨p.target,⟨e,p.block,0,some p.count⟩,.live (p.count*e.bytes)⟩

theorem Place.size (p : Place) (e : Element) :
    (p.view e).length = some p.count := by
  apply TypedArrays.live_length
  exact ⟨Nat.zero_le _,by change 0 + _ ≤ _;rw [Nat.zero_add];exact Nat.le_refl _⟩

structure State where
  log : List Event := []
  place : Option Place := none
  raw : Column := []
  error : Option ObjectId := none
  bad : Bool := false

abbrev Memory := Heap State

def emit (h : Memory) (ev : Event) : Memory := {h with extra:={h.extra with log:=h.extra.log++[ev]}}

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def exception (h : Memory) : Outcome State V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),{t with extra:={t.extra with error:=some id}})

def callable (h : Memory) (i : ObjectId) :=
  TypedStaticGate.callable ⟨h.nodes,{}⟩ i

def conversion (call : Calls State) : Conversion.Operations State where
  get h i key := get call h i key (.object i) h.nodes.length
  callable h v := match v with
    | .object fn => callable h fn
    | _ => false
  call h v self args := do
    let .object fn := v | none
    return call fn self args h

def length (call : Calls State) (h : Memory) (i : ObjectId) : Option (Outcome State Nat) := do
  let got ← get call h i lengthKey (.object i) h.nodes.length
  got.bind fun x t => do
    let .primitive (.number n) := x | none
    return (.normal (ArraySearch.toLength (ArraySearch.truncate n)),t)

def install (s : State) (w : Witness) : Option State := do
  guard s.place.isNone
  let some n := w.view.fixed | none
  return {s with place:=some ⟨w.id,w.view.buffer,n⟩}

def append (big : Bool) (raw : V) (h : Memory) : Option (Outcome State Unit) := do
  match raw with
  | .object _ => none
  | .symbol _ => return (.typeError,h)
  | .primitive d =>
    match ← TypedArrayWrite.scalar big d with
    | .normal _ => return (.normal (),{h with extra:={h.extra with raw:=h.extra.raw ++ [d]}})
    | .typeError => return (.typeError,h)
    | .throwValue err => return (.throwValue err,h)

def put (big : Bool) (call : Calls State) (h : Memory) (i k : Nat) (v : V) :
    Option (Outcome State Unit) := do
  let p ← h.extra.place
  guard (p.target = i ∧ k = h.extra.raw.length ∧ k < p.count)
  let first ← Conversion.Exotic.run (conversion call) Symbols.Constant.toPrimitive.id h
    (some .number) v
  first.bind (append big)

def ops (big : Bool) (call : Calls State) : TypedArrays.ObjectInput.Ops State where
  hooks := ⟨call,callable⟩
  length := length call
  put := put big call
  attach := install

theorem compatible (big : Bool) (call : Calls State) (e f : Element) :
    Compatible (ops big call) e f := fun _ _ _ => rfl

def base (arg : Object) : Memory := ⟨(TypedInput.world arg).nodes,{}⟩

def argument (p : Program) : Object :=
  let input := ordinary.put lengthKey (.fresh (num p.length))
  let prop := match p.hazard with
    | .getter => Descriptor.accessor (some getter) none false false
    | .object => .fresh (.object record)
    | .symbol => .fresh (.symbol (Symbols.Constant.iterator.id+1))
  input.put (indexKey 2) prop

def initial (p : Program) : Memory :=
  (base (argument p)).setNode record (ordinary.put Conversion.valueOfKey
    (.fresh (.object TypedStaticGate.Id.valueOf)))

def call : Calls State := fun fn self args h =>
  if args ≠ [] then unsupported h
  else if fn = getter ∧ self = .object src then exception (emit h .getter)
  else if fn = TypedStaticGate.Id.valueOf ∧ self = .object record then exception (emit h .valueOf)
  else unsupported h

def seed (h : Memory) (i : Nat) : Option Memory := do
  let (.normal true,t) ← Objects.set call h src (indexKey i) (.primitive (.big 0))
    (.object src) h.nodes.length | none
  return t

def prepare (p : Program) : Option Memory :=
  if p.initialized then do seed (← seed (initial p) 0) 1 else some (initial p)

def Seeded (h : Memory) (i : Nat) (t : Memory) := Objects.Set call h src (indexKey i)
  (.primitive (.big 0)) (.object src) h.nodes.length (.normal true,t)

theorem seeded {h t : Memory} {i : Nat} (ok : seed h i = some t) : Seeded h i t := by
  obtain ⟨⟨result,u⟩,put,final⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal b =>
    cases b
    · cases final
    · cases final;exact set_iff.mpr put
  | _ => cases final

def Prepared (p : Program) (h : Memory) :=
  if p.initialized then ∃ t, Seeded (initial p) 0 t ∧ Seeded t 1 h else initial p = h

theorem prepared {p : Program} {h : Memory} (ok : prepare p = some h) : Prepared p h := by
  rw [prepare] at ok
  rw [Prepared]
  cases w : p.initialized <;> rw [w] at ok
  all_goals simp only [↓reduceIte,Bool.false_eq_true] at *
  · exact Option.some.inj ok
  · obtain ⟨t,first,last⟩ := Assign.bind_some_iff.mp ok
    exact ⟨t,seeded first,seeded last⟩
end JsProof.Test262.TypedInputCells
