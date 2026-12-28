import Test262TypedStaticGateRead
import ObjectExoticPrimitive
import Test262ProtocolSymbol
import ObjectArrayCreate

/-!
An ordinary object heap for the observed portion of each callback.
Accessor receivers, arguments, constructor arity and error identities
are explicit. An unsupported action leaves the accepted fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGate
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
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)



namespace Id
def root := 0
def arrayProto := 1
def errorProto := 2
def getter := 3
def valueOf := 4
def openIt := 5
def next := 6
def iter := 7
def src := 8
def lengthObject := 9
def method := 10
def ctor := 11
def intrinsic := 12
def typed := 13
def record := 14
def list := 15
def customProto := 16
def fromFn := 17
def ofFn := 18
def fresh := 19
end Id

def symbol := Symbols.Constant.iterator.id
def iteratorKey := Key.symbol symbol
def ordinary : Object := {prototype := some Id.root}
def errorObject : Object := {prototype := some Id.errorProto}

inductive Event where
  | size | convert | getIterator | openIt | advance | read | count
  | custom (args : List V)
  deriving Repr, DecidableEq, Lean.ToExpr

structure State where
  log : List Event := []
  count : Nat := 0
  error : Option ObjectId := none
  bad : Bool := false
  deriving DecidableEq

abbrev Memory := Heap State

def source : Source → Object
  | .empty => Arrays.build (some Id.arrayProto) 0 []
  | .length => ordinary.put lengthKey (.accessor (some Id.getter) none false false)
  | .convert => ordinary.put lengthKey (.fresh (.object Id.lengthObject))
  | .count | .getIter => ordinary.put iteratorKey (.accessor (some Id.getter) none false false)
  | _ => ordinary.put iteratorKey (.fresh (.object Id.openIt))

def intrinsic : Object :=
  (ordinary.put (key "from") (.data (.object Id.fromFn) true false true)).put (key "of")
    (.data (.object Id.ofFn) true false true)

def concrete : Object := {prototype := some Id.intrinsic}

def initial (src : Source) : Memory :=
  let array := (Arrays.build (some Id.root) 0 []).put iteratorKey
    (.data (.object Id.openIt) true false true)
  let iterator := ordinary.put nextKey (.fresh (.object Id.next))
  let object := ordinary.put Conversion.valueOfKey (.fresh (.object Id.valueOf))
  let list := Arrays.build (some Id.arrayProto) 0 []
  ⟨[{},array,ordinary,ordinary,ordinary,ordinary,ordinary,iterator,source src,object,
    ordinary,ordinary,intrinsic,concrete,ordinary,list,ordinary,ordinary,ordinary],{}⟩

def Argument.value : Argument → V
  | .empty => .object Id.list
  | .record => .object Id.record
  | .symbol => .symbol (Symbols.Constant.iterator.id + 1)
  | .literal d => .primitive d

def Ctor.value (inside : Bool) : Ctor → V
  | .detached _ => .undef
  | .concise => .object Id.method
  | .typed => .object (if inside then Id.typed else Id.intrinsic)
  | .object | .throwing => .object Id.ctor

def Call.context (p : Program) (c : Call) : Context :=
  let extras := c.extra.map Argument.value
  let args := match c.method with
    | .from => Input.from (.object Id.src) (extras.getD .undef) .undef symbol
    | .ofItems => Input.ofItems extras.toList
  ⟨p.ctor.value p.family.isSome,args⟩

def emit (h : Memory) (event : Event) : Memory :=
  {h with extra := {h.extra with log := h.extra.log ++ [event]}}

def incremented (h : Memory) : Memory :=
  {h with extra := {h.extra with count := h.extra.count+1}}

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra := {h.extra with bad := true}})

def exception (h : Memory) : Outcome State V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),{t with extra := {t.extra with error := some id}})

def fresh (h : Memory) (o : Object) : Outcome State V :=
  let (id,t) := h.allocate o
  (.normal (.object id),t)

def getter (src : Source) (h : Memory) : Outcome State V :=
  match src with
  | .length => exception (emit h .size)
  | .getIter => exception (emit h .getIterator)
  | .count => (.normal .undef,incremented (emit h .count))
  | .read => exception (emit h .read)
  | _ => unsupported h

def opened (src : Source) (h : Memory) : Outcome State V :=
  match src with
  | .openIt => exception (emit h .openIt)
  | .next | .read | .empty => (.normal (.object Id.iter),emit h .openIt)
  | _ => unsupported h

def advance (src : Source) (h : Memory) : Outcome State V :=
  let t := emit h .advance
  match src with
  | .next => exception t
  | .read => fresh t (ordinary.put valueKey (.accessor (some Id.getter) none false false))
  | .empty => fresh t ((ordinary.put doneKey (.fresh (flag true))).put valueKey (.fresh .undef))
  | _ => unsupported h

def call (src : Source) : Calls State := fun fn receiver args h =>
  if args ≠ [] then unsupported h
  else if fn = Id.getter ∧ receiver = .object (if src = .read then Id.fresh else Id.src) then
    getter src h
  else if fn = Id.valueOf ∧ src = .convert ∧ receiver = .object Id.lengthObject then
    exception (emit h .convert)
  else if fn = Id.openIt ∧ receiver = .object Id.src then opened src h
  else if fn = Id.next ∧ receiver = .object Id.iter then advance src h
  else unsupported h

def callable (_ : Memory) (i : ObjectId) :=
  decide (i = Id.getter ∨ i = Id.openIt ∨ i = Id.valueOf ∨ i = Id.next ∨ i = Id.method ∨
    i = Id.ctor ∨ i = Id.intrinsic ∨ i = Id.typed ∨ i = Id.fromFn ∨ i = Id.ofFn)

def hooks (src : Source) : Hooks State := ⟨call src,callable⟩
def ctor (_ : Memory) (i : ObjectId) := decide (i = Id.ctor ∨ i = Id.typed ∨ i = Id.intrinsic)

def construct (p : Program) (h : Memory) (i : ObjectId) (args : List V) :
    Option (Outcome State V) := do
  guard (i = Id.ctor)
  let t := emit h (.custom args)
  match p.ctor with
  | .object => return fresh t {prototype := some Id.customProto}
  | .throwing => return exception (incremented t)
  | _ => none

def coercion (src : Source) : Conversion.Operations State where
  get h i k := get (call src) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object id => callable h id
    | _ => false
  call h v receiver args := do
    let .object id := v | none
    return call src id receiver args h

def lengthOf (src : Source) (h : Memory) (i : ObjectId) : Option (Outcome State Nat) := do
  let got ← get (call src) h i lengthKey (.object i) h.nodes.length
  got.bind fun x t => do
    let out ← Conversion.Exotic.run (coercion src) Symbols.Constant.toPrimitive.id t (some .number) x
    out.bind fun raw u => do
      let .primitive (.number n) := raw | none
      return (.normal (ArraySearch.toLength (ArraySearch.truncate n)),u)

def ops (p : Program) : Ops State where
  hooks := hooks p.input
  constructor := ctor
  construct := construct p
  slots := fun _ _ => none
  load := fun _ _ => .detached
  length := lengthOf p.input
  put := fun _ _ _ _ => none

def Method.id : Method → ObjectId
  | .from => Id.fromFn
  | .ofItems => Id.ofFn

def Method.Resolved (src : Source) (m : Method) :=
  let h := initial src
  let found := fun i => Get (call src) h i (key m.name) (.object i) h.nodes.length
    (.normal (.object m.id),h)
  found Id.typed ∧ found Id.intrinsic ∧ callable h m.id = true ∧ ctor h m.id = false

theorem resolved (src : Source) (m : Method) : m.Resolved src := by
  cases m <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

theorem constructor_distinction (h : Memory) :
    ctor h Id.intrinsic = true ∧ ctor h Id.typed = true ∧ ctor h Id.ctor = true ∧
    callable h Id.method = true ∧ ctor h Id.method = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TypedStaticGate
