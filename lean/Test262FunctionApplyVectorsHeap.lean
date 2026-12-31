import Test262FunctionCallVectors
import ObjectArrayFromWrites
import ObjectArrayCallback
import ObjectToPrimitive

/-! In this projection addresses 0, 1, 2 and 3 denote Object.prototype,
Array.prototype, the iterator and thisObj. Address 4 is always
the array-like argument, address 5 its optional length object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def selfId : V := .object 3
def argsId : V := .object 4
def inputId : V := .object 5
def targetId : V := .object 10

def text (s : String) : V := .primitive (.text (ascii s))

structure State where
  answer : V := .undef
  seen : V := .undef
  steps : Nat := 9
  calls : Nat := 0

abbrev World := Heap State
def node : Object := {prototype := some 0}

def initial (source : Object) (extra : State := {}) (box : Object := node) : World :=
  ⟨[{},node,node,node,source,box,node,node,node,node,node,node,node,node,node],extra⟩

def callable (_ : World) (i : ObjectId) := i == 10

def inert : Calls State := fun _ _ _ h => (.typeError,h)

def numeric (h : World) : V → Option (Outcome State ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def searchWith (calls : Calls State) : ArraySearch.Ops State :=
  ArraySearch.ordinary calls (fun _ _ => none) numeric

def basic : ArraySearch.Ops State := searchWith inert

def applied (ops : ArraySearch.Ops State) (budget : Nat) (invoke : FunctionDispatch.Invoke State)
    (h : World) (arg : V) := applyWith .function callable ops budget invoke h targetId arg argsId

theorem enabled {h} : callable h 10 = true := rfl

theorem returned {ops budget invoke h arg v s} :
    applied ops budget invoke h arg = some (.normal v,s) ↔
    ∃ vs t, Collected ops h 4 budget vs t ∧ invoke t 10 arg vs = some (.normal v,s) :=
  returned_iff enabled

def done : FunctionDispatch.Invoke State :=
  fun h _ _ _ => some (.normal .undef,{h with extra := {h.extra with calls := h.extra.calls + 1}})

end JsProof.Test262.FunctionApplyVectors
