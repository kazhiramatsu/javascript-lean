import Test262TemporalShiftEdgeCheck

/-!
A single realm includes distinct constructors and prototypes for both plain inputs, the ZonedDateTime factory, both arithmetic methods, the duration and the caught error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Ready)
open TemporalShiftError (Env site)
open TemporalStringPrecision (Bound bound)
variable {S : Type} {w u t z m : World S} {e : Env} {r : Realm} {b b' : Binding}
  {i j k h n fn : ObjectId} {a : Args} {d : Duration} {strict sub : Bool}
  {x : Receiver} {p : Local} {src : Origin} {q : Program}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalMonthOverflow (Stored)
open TemporalTypes (Clean)

structure Handles where
  negated : ObjectId
  fromString : ObjectId
  date : ObjectId
  dateMethod : ObjectId
  dateTime : ObjectId
  dateTimeMethod : ObjectId

variable {l : Handles} {f : Family}

def Handles.ctor (l : Handles) (f : Family) :=
  if f = .date then l.date else l.dateTime

def Handles.method (l : Handles) (f : Family) :=
  if f = .date then l.dateMethod else l.dateTimeMethod

structure Projection (e : Env) (l : Handles) (f : Family) (w : World S) : Prop where
  ctor : ValueSlot w.heap e.base.root f.name (l.ctor f)
  prototype : PrototypeSlot w.heap (l.ctor f) (e.base.prototype f)
  method : ValueSlot w.heap (e.base.prototype f) "toZonedDateTime" (l.method f)
  calls : e.base.calls (l.ctor f) = true ∧ e.base.calls (l.method f) = true

theorem Projection.keep (h : Projection e l f w) (ext : w.extendsHeap t) : Projection e l f t :=
  ⟨TemporalBrand.keeps ext h.ctor,TemporalBrand.keeps ext h.prototype,
    TemporalBrand.keeps ext h.method,h.calls⟩

structure Home (e : Env) (l : Handles) (w : World S) : Prop where
  live : TemporalMonthOverflow.Live e l.negated .zonedDateTime w
  clean : Clean e.base w
  date : Projection e l .date w
  dateTime : Projection e l .dateTime w
  fromString : ValueSlot w.heap e.base.ctor "from" l.fromString
  callable : e.base.calls l.fromString = true

theorem Home.keep (h : Home e l w) (ext : w.extendsHeap t) : Home e l t :=
  ⟨h.live.keep ext,h.clean.preserved ext,h.date.keep ext,h.dateTime.keep ext,
    TemporalBrand.keeps ext h.fromString,h.callable⟩

open TemporalBuiltin.Example (box owner)
open TemporalShiftError (methods numbers)

def initial : Env :=
  ⟨⟨⟨0,1,2,3,(fun f => if f = .duration then 9 else if f = .date then 14 else
    if f = .dateTime then 17 else 4),5,
    fun i => [3,5,7,8,10,12,13,15,16,18,19].contains i⟩,6,7⟩,10,8,11⟩

def hooks : Handles := ⟨12,19,13,15,16,18⟩

def mainObject : Object :=
  ((TemporalShiftError.namespaceObject .zonedDateTime).put
    (key "PlainDate") (.data (.object 13) true false true)).put
    (key "PlainDateTime") (.data (.object 16) true false true)

def zonedCtor := (owner 4).put (key "from") (.data (.object 19) true false true)
def world : World Unit :=
  ⟨⟨[mainObject,{}, {},zonedCtor,methods,{},box "constructor" 7,{},owner 9,
      box "negated" 12,{},numbers,{},owner 14,box "toZonedDateTime" 15,{},owner 17,
      box "toZonedDateTime" 18,{},{}],()⟩,fun _ => none,0⟩

theorem possible : Home initial hooks world := by
  have ctx : TemporalShiftError.Context initial .zonedDateTime world := by
    refine ⟨?_,by decide,⟨mainObject,rfl,rfl⟩,⟨owner 9,rfl,rfl⟩,⟨rfl,rfl⟩,⟨numbers,rfl,rfl⟩⟩
    intro sub
    refine ⟨⟨mainObject,rfl,rfl⟩,⟨zonedCtor,rfl,rfl⟩,⟨methods,?_,?_⟩,?_,
      ⟨box "constructor" 7,rfl,rfl⟩⟩ <;> cases sub <;> rfl
  exact ⟨⟨ctx,⟨box "negated" 12,rfl,rfl⟩,rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨⟨mainObject,rfl,rfl⟩,⟨owner 14,rfl,rfl⟩,⟨box "toZonedDateTime" 15,rfl,rfl⟩,rfl,rfl⟩,
    ⟨⟨mainObject,rfl,rfl⟩,⟨owner 17,rfl,rfl⟩,⟨box "toZonedDateTime" 18,rfl,rfl⟩,rfl,rfl⟩,
    ⟨zonedCtor,rfl,rfl⟩,rfl⟩

end JsProof.Test262.TemporalShiftEdge
