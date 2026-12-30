import Test262BinaryStore
import ObjectDate
import ObjectDateHint

/-!
Each trial assigns a fresh Date to the var binding. Its prototype has both ordinary conversion methods, plus the non-writable symbol method. The current text of the epoch is a parameter, with no fixed timezone or timezone-name spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorClock
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key str flag num ascii)
open BinaryScript (Call State World record)

def protoId := BinaryScript.initial.nodes.length
def exoticId := protoId + 1
def showId := protoId + 2
def valueId := protoId + 3
def symbol := BinaryScript.arithmetic.symbol

def proto : Object := {
  prototype := some ObjectBox.Brand.ordinary.prototype
  properties := [
    (.symbol symbol,.data (.object exoticId) false false true),
    (Conversion.toStringKey,.data (.object showId) true false true),
    (Conversion.valueOfKey,.data (.object valueId) true false true)]
}

def initial : Dates.World State :=
  let h := BinaryScript.initial
  let nodes := h.nodes ++
    [proto,ObjectBox.functionObject 1,ObjectBox.functionObject 0,ObjectBox.functionObject 0]
  ⟨{h with nodes}, fun _ => none⟩

def receiver : Object := {prototype := some protoId}
def nowId := initial.heap.nodes.length
def date : V := .object nowId
def allocated := initial.push receiver (some (Dates.Epoch.clip 0))
def ready := BinaryScript.put allocated.heap "date" date

theorem initialized :
    initial.heap.node nowId = none ∧ allocated.heap.node nowId = some receiver ∧
    allocated.internal nowId = some (.finite 0) ∧ initial.extendsHeap allocated :=
  Dates.World.pushed initial receiver (some (Dates.Epoch.clip 0))

theorem methods :
    BinaryScript.lookup ready "date" = some date ∧
    BinaryScript.readData ready nowId (.symbol symbol) = some (.object exoticId) ∧
    BinaryScript.readData ready nowId Conversion.toStringKey = some (.object showId) ∧
    BinaryScript.readData ready nowId Conversion.valueOfKey = some (.object valueId) :=
  ⟨rfl,rfl,rfl,rfl⟩

def called (fn : ObjectId) (args : List V) : Call := ⟨fn,date,args⟩

def guarded (s : Text) (h : World) (self : V) (args : List V) : BinaryScript.Run := do
  let world := {allocated with heap := h}
  let (result,t) ← Dates.enter (A := V) world self args fun _ epoch _ w =>
    if epoch = .finite 0 then some (.normal (.primitive (.text s)),w) else none
  pure (result,t.heap)

theorem honest (s h) :
    guarded s h date [] = some (.normal (.primitive (.text s)),h) := rfl

theorem wrong (s h) : guarded s h (.object protoId) [] = some (.typeError,h) := rfl

-- These are the ordinary calls made by the generic Date symbol method, or
-- made explicitly by the script. The inherited number method is unreachable.
def plain (s : Text) : Conversion.Operations State :=
  { BinaryScript.conversion with
    callable := fun h v => v == .object showId || v == .object valueId ||
      BinaryScript.conversion.callable h v
    call := fun h f self args =>
      if f == .object showId then guarded s (record h showId self args) self args
      else if f == .object valueId then none
      else BinaryScript.conversion.call h f self args }

def hint := Conversion.Exotic.argument none

def operations (s : Text) : Conversion.Operations State :=
  { plain s with
    callable := fun h v => v == .object exoticId || (plain s).callable h v
    call := fun h f self args =>
      if f == .object exoticId then
        match args with
        | [v] => Dates.ToPrimitive.run (plain s) (record h exoticId self args) self v
        | _ => none
      else (plain s).call h f self args }

def arithmetic (s : Text) : Objects.Compound.Arithmetic State :=
  {BinaryScript.arithmetic with conversion := operations s}

def displayed (h : World) := record h showId date []
def converted (h : World) := displayed (record h exoticId date [hint])

theorem default_order (s : Text) :
    Dates.ToPrimitive.Steps (plain s) (record ready exoticId date [hint]) hint date
      (.normal (.primitive (.text s)),converted ready) ∧
    Objects.Compound.Converted (arithmetic s) .add ready date
      (.normal (.primitive (.text s)),converted ready) :=
  ⟨Dates.ToPrimitive.run_iff.mp rfl, Objects.Compound.convert_iff.mp rfl⟩

end JsProof.Test262.OperatorClock
