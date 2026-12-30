import Test262DateJSONCall
import Test262Assert
import ObjectDateCallNow

/-! Ordinary graph for Date.prototype.toJSON, Object.prototype,
the JSON object, and the Math.PI data property. All method and
getter closures have independent numeric identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

inductive Return where
  | primitive (x : Datum)
  | object
  | array
  | captured
  deriving Lean.ToExpr

inductive Code where
  | method (notify : Bool) (answer : Return)
  | raises (n : Nat)
  | bomb (message : Text)
  | supplies (verify : Bool) (answer : Datum)
  deriving Lean.ToExpr

structure Locals where
  called : Datum := .undef
  asserted : Datum := .undef
  original : Option ObjectId := none
  result : Option ObjectId := none
  methods : List (ObjectId × Code) := []
  events : List DateJSONCall.Event := []
  invalid : Bool := false
  deriving Lean.ToExpr

abbrev H := Heap Locals
abbrev W := World Locals
abbrev Out := Outcome Locals V

def pi : Datum := .number (.ofBits 0x400921fb54442d18)

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || i == 21 || i == 22 || i == 23 || i == 26}

def math := ({} : Object).put (key "PI") (.data (.primitive pi) false false false)
def json := DateJSONRealm.put {} "stringify" 26
def common := DateJSONRealm.put DateJSONRealm.objectProto "hasOwnProperty" 23
def date := DateJSONRealm.put {DateJSONRealm.proto with prototype:=some 7} "setTime" 22
def funObject := DateHintRealm.fn
def method := funObject.put (key "length") (.data (num 1) false false true)
def tail := [DateJSONCall.errorProto,DateJSONCall.errorCtor,funObject,funObject,math,json,funObject]

def initial : W :=
  let w := DateJSONRealm.world ({} : Locals) tail
  {w with heap:=((w.heap.setNode 1 date).setNode 7 common).setNode 11 method}

structure Captured : Prop where
  prototype : IntrinsicOwn.Reads initial.heap 0 (key "prototype") (.object 1)
  lookup : IntrinsicOwn.Reads initial.heap 1 (key "toJSON") (.object 11)
  ownMethod : ∀ call, Get call initial.heap 1 (key "hasOwnProperty") (.object 1) 2
    (.normal (.object 23),initial.heap)
  actual : IntrinsicOwn.Present initial.heap 1 (key "toJSON") true
  callable : IntrinsicType.typeOf realm.calls (.object 11) = str "function"
  length : IntrinsicOwn.Reads initial.heap 11 (key "length") (num 1)
  stringify : IntrinsicOwn.Reads initial.heap 25 (key "stringify") (.object 26)
  constant : IntrinsicOwn.Reads initial.heap 24 (key "PI") (.primitive pi)

theorem captured : Captured :=
  ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,
    ⟨date,rfl,rfl⟩,rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

def same (x y : Datum) := Harness.accepts (some true) x y

theorem compared {x y} (ok : same x y = true) :
    Harness.Returns (some true) x y := (Harness.accepts_iff _ _ _).mp ok

theorem guarded {p : Prop} [dec : Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  cases dec with
  | isTrue b => exact b
  | isFalse _ => cases h

end JsProof.Test262.DateJSONSequence
