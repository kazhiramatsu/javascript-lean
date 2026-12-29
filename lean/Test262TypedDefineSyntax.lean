import Test262TypedWindow
import Test262DescriptorHelpers

/-!
A compact IR for fresh and closed receivers, partially specified data
and accessor descriptors and genuine propertyHelper.js observations.
The order of operations in this list is also the order consumed by the reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

inductive Style where
  | basic | symbols | absent | redefine | closedSymbols
  | namedData | namedMethods | closedData | closedMethods
  deriving Repr, Lean.ToExpr, DecidableEq

def Style.loop : Style → Bool
  | .namedData | .namedMethods | .closedData | .closedMethods => true
  | _ => false

def Style.onlyFixed : Style → Bool
  | .basic | .symbols => false
  | _ => true

def Style.helper : Style → Bool
  | .absent | .closedSymbols => false
  | _ => true

def Style.variable : Style → String
  | .namedData => "sample1"
  | .namedMethods => "sample2"
  | .closedData => "sample3"
  | .closedMethods => "sample4"
  | _ => "sample"

inductive Name where
  | foo | bar | first | second | indexLabel | bound
  deriving Repr, Lean.ToExpr, DecidableEq

def Name.ref (k : Key) : Name → Key
  | .foo => key "foo"
  | .bar => key "bar"
  | .first | .indexLabel => .symbol 40
  | .second => .symbol 41
  | .bound => k

inductive Attr where
  | data | configurable | linked
  | methods | enumerable | anonymous | permanent | both
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Action where
  | functions (getterFirst : Bool)
  | symbol (name : Name)
  | put (name : Name)
  | close
  | define (name : Name) (attr : Attr) (ok : Bool)
  | value (name : Name)
  | check (name : Name) (test : Probe)
  | absent (name : Name) (reflect : Bool)
  | descriptor (name : Name)
  | pair
  | enumerable
  | firstMissing
  | emptyLength
  deriving Repr, Lean.ToExpr

def Style.steps : Style → List Action
  | .basic =>
    [.define .foo .data true,.value .foo,.check .foo (.writable false),
     .check .foo (.configurable false),.check .foo (.enumerable false),.functions false,
     .define .bar .methods true,.descriptor .bar,.pair,.check .bar (.enumerable false),
     .check .bar (.configurable true)]
  | .symbols =>
    [.symbol .first,.define .first .configurable true,.value .first,.check .first (.writable false),
     .check .first (.enumerable false),.check .first (.configurable true),.symbol .second,
     .functions false,.define .second .enumerable true,.descriptor .second,.pair,.enumerable,
     .check .second (.configurable false)]
  | .absent =>
    [.close,.define .foo .data false,.absent .foo false,
     .define .bar .anonymous false,.absent .bar false]
  | .redefine =>
    [.put .foo,.put .bar,.close,.define .foo .data true,.value .foo,.check .foo (.enumerable true),
     .check .foo (.writable true),.check .foo (.configurable true),.functions true,
     .define .bar .permanent true,.descriptor .bar,.pair,.check .bar (.enumerable false),
     .check .bar (.configurable false)]
  | .closedSymbols =>
    [.close,.define .foo .data false,.absent .foo true,.symbol .indexLabel,
     .define .indexLabel .data false,.absent .indexLabel true]
  | .namedData =>
    [.define .bound .linked true,.value .bound,.check .bound (.enumerable false),
     .check .bound (.writable true),.check .bound (.configurable true),.firstMissing,.emptyLength]
  | .namedMethods =>
    [.define .bound .both true,.descriptor .bound,.check .bound (.enumerable true),.pair,
     .check .bound (.configurable false),.firstMissing,.emptyLength]
  | .closedData => [.close,.define .bound .linked false,.absent .bound false]
  | .closedMethods => [.close,.define .bound .both false,.absent .bound false]

def loopStyles : List Style := [.namedData,.namedMethods,.closedData,.closedMethods]

def fortyTwo (big : Bool) : V := .primitive (if big then .big 42 else .number (.ofNat 42))

def source (k : Family) (s : Style) : Sample :=
  let x := if k = .big then [Datum.big 42,.big 43]
           else [.number (.ofNat 42),.number (.ofNat 43)]
  ⟨k,true,false,false,if s.loop then [] else x⟩

def selected (s : Style) (flags : Features) :=
  if s.onlyFixed then flags.factories.filter fun f => !tracks f else flags.factories

def labels := ["1.0","+1","1000000000000000000000","0.0000001"]

def refs := labels.map key

def Slot (k : Key) := k = key "foo" ∨ k = key "bar" ∨ k = .symbol 40 ∨
    k = .symbol 41 ∨ k ∈ refs

def available (s : Style) (k : Key) := if s.loop then k ∈ refs else k = key "foo"

inductive Area where
  | ordinary | closed | numeric
  deriving Repr, Lean.ToExpr, DecidableEq

def Area.accepts : Area → Style → Bool
  | .ordinary,.basic | .ordinary,.symbols | .ordinary,.redefine
  | .closed,.closedSymbols | .closed,.absent | .numeric,.namedData => true
  | _,_ => false

structure Program where
  family : Family
  style : Style
  deriving Repr, Lean.ToExpr
end JsProof.Test262.TypedDefine
