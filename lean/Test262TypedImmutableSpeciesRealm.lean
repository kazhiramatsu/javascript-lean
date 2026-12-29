import Test262TypedImmutableSpeciesInput
import ObjectTypedImmutableCreate
import ObjectDefineOwn

/-!
A fresh receiver and a separate holder acquire own non-enumerable
accessors. The getter, species function and immutable destination
have different identities. A successful constructor records its
requested length and returns the fresh view, not its this object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

inductive Event where
  | holder | species | construct | returned
  | visit (i : Nat)
  | first | last
  deriving Repr, DecidableEq

def Event.label : Event → Datum
  | .holder => .text (ascii "get ta.constructor")
  | .species => .text (ascii "get ta.constructor[Symbol.species]")
  | .construct => .text (ascii "construct result")
  | .returned => .text (ascii "return result")
  | .visit i => .text (ascii ("filter index " ++ toString i))
  | .first => .text (ascii "start.valueOf")
  | .last => .text (ascii "end.valueOf")

structure State where
  events : List Event := []
  kept : List V := []
  request : Option Nat := none

abbrev Memory := Heap State

def accessor (k : Key) (id : Nat) : Object :=
  {properties := [(k,.accessor (some id) none false false)]}

def valueOf (id : Nat) : Object :=
  {properties := [(Conversion.valueOfKey,.fresh (.object id))]}

def symbol := Key.symbol 2
def realm : List Object :=
  [accessor ctorKey 4, accessor symbol 5, {}, {}, {}, {}, {}, valueOf 9, valueOf 10, {}, {}, {}, {}, {}, {}]

def point (s : State) : Memory := ⟨realm,s⟩

def log (s : State) (ev : Event) := {s with events:=s.events ++ [ev]}

def getter : Calls State := fun id receiver args h =>
  match id,receiver,args with
  | 4,.object 0,[] => (.normal (.object 1),{h with extra:=log h.extra .holder})
  | 5,.object 1,[] => (.normal (.object 6),{h with extra:=log h.extra .species})
  | 9,.object 7,[] => (.normal (num 0),{h with extra:=log h.extra .first})
  | 10,.object 8,[] => (.normal (num 2),{h with extra:=log h.extra .last})
  | _,_,_ => (.typeError,h)

def choice : SpeciesConstructor.Ops State :=
  ⟨12,2,getter,2,fun _ i => decide (i = 6 ∨ i = 12)⟩

def installed (k : Key) (id : Nat) :=
  Objects.Properties.Applied {} k {getter:=some (some id)} (accessor k id)

theorem setup : TypedArrayIndex.Classified ctorKey .ordinary ∧
    installed ctorKey 4 ∧ installed symbol 5 :=
  ⟨TypedArrayIndex.classified_iff.mp rfl,Objects.Properties.define_iff.mp rfl,
    Objects.Properties.define_iff.mp rfl⟩

def lookup (s : State) := log (log s .holder) .species

theorem selected (s : State) :
    SpeciesConstructor.Selected choice (point s) 0 (.normal 6,point (lookup s)) :=
  SpeciesConstructor.run_iff.mp rfl

def entered (s : State) (n : Nat) : State := {log s .construct with request:=some n}
def finished (s : State) (n : Nat) := log (entered s n) .returned

def ops (w : World) (e : Element) (m : Nat) : TypedArrays.Species.Ops State where
  select := choice
  construct ctor args h :=
    match ctor,args with
    | 6,.size n => some (.normal (.object 3),{h with extra:=finished h.extra n})
    | _,_ => none
  slots h := if h.extra.request.isSome then TypedImmutableGate.slots e m else fun _ => none
  load _ := w.load

variable {w : World} {e : Element} {le : Bool} {xs : Column}

theorem returned (frozen : Prepared e le xs w) (s : State) (n : Nat) (a : Snapshot) :
    Produced (ops w e xs.length) (fun _ => w.locked) .write (receiver a) (.size n)
      (point s) (.typeError,point (finished (lookup s) n)) :=
  TypedArrays.Immutable.Create.locked_after (ctor:=6) (u:=point (lookup s)) (v:=.object 3)
    (i:=3) (a:=(full e xs.length 1).view) (selected s) rfl rfl frozen.protectedBytes
end JsProof.Test262.TypedImmutableSpecies
