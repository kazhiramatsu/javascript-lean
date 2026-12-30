import Test262RegExpReplacementCall
import ObjectGlobalVar
import ObjectRegExpConstruct

/-! Three routes to the intrinsic constructor. In a call expression
the IsRegExp test still happens before any possible constructor
short circuit. The admitted inputs cannot trigger that return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpFactoryRendering
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpDisplay (Render Original)
open RegExpReplacementRendering (compact grouped install validPair paired Pair)
open RegExpConstructor (raw ready protoKey sourceKey Converted Initialized)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)

inductive Argument where
  | saved (s flags : Text)
  | converter (s flags : Text)
  | nullish
  deriving Lean.ToExpr

def Argument.pattern : Argument → Text
  | .saved s _ | .converter s _ => s
  | .nullish => Assignments.ascii "null"

def Argument.flags : Argument → Text
  | .saved _ f | .converter _ f => f
  | .nullish => []

def Argument.result : Argument → Key
  | .nullish => key "__re"
  | _ => key "__instance"

def Argument.call : Argument → Bool
  | .nullish => false
  | _ => true

def Argument.expectedRef : Argument → Bool
  | .saved .. => true
  | _ => false

def Argument.original (a : Argument) : Original := ⟨a.pattern,a.flags⟩

def Argument.input (h : World) : Argument → Objects.Value
  | .saved s _ => text s
  | .converter .. => .object h.nodes.length
  | .nullish => .primitive .null

def Argument.compute (a : Argument) := RegExpModifier.compile ⟨a.pattern,some a.flags⟩

def bound (a : Argument) :=
  Strings.allowed a.pattern && Strings.allowed a.flags

def root := RegExpReplacementRendering.initial.heap
def localKey := key "__re"

def callback (h : World) := h.nodes.length + 1
def parent (h : World) := h.nodes.length + 2

def literal : Object := {prototype := some 0}
def callbackBody (h : World) := StringScripts.proto functionPrototype
  [(key "prototype",.data (.object (parent h)) true false false)]
def callbackPrototype (h : World) := StringScripts.proto 0
  [(key "constructor",BoxedBrand.link (callback h))]

def record (h : World) : World :=
  let t := (h.allocate literal).2
  let u := (t.allocate (callbackBody h)).2
  let w := (u.allocate (callbackPrototype h)).2
  w.setNode h.nodes.length (literal.put Conversion.toStringKey
    (.data (.object (callback h)) true true true))

def before (h : World) : Argument → World
  | .converter .. => record h
  | _ => h

def primitive (h : World) (a : Argument) : Conversion.Operations State where
  get := StringScripts.lookup
  callable _ fn := decide (fn = .object (callback h))
  call t fn recv args :=
    match a with
    | .converter s _ => if fn = .object (callback h) ∧ recv = .object h.nodes.length ∧
        args = [] then some (.normal (text s),t) else none
    | _ => none

def operations (h : World) (a : Argument) :=
  {StringScripts.operations with conversion := primitive h a}

def factory (h : World) (a : Argument) : RegExpConstructor.Ops State :=
  ⟨operations h a,ctor,StringFlags.prototype,getter,getter,3,fun _ => none,
    fun s f => (RegExpModifier.compile ⟨s,some f⟩).isSome⟩

def rawState (h : World) (a : Argument) :=
  ((before h a).allocate (raw StringFlags.prototype)).2

end JsProof.Test262.RegExpFactoryRendering
