import Test262ProtoRealmRead

/-!
Construction across distinct intrinsic environments. The source grammar
keeps the realm that allocates a wrapper distinct from the target callable,
constructor and the expected side of a prototype assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProtoRealm.Tokens
def lexAll := ProtoRealm.lexAll

inductive Brand where
  | object | array | date | boolean | function | generatorFunction | generator
  deriving Repr, DecidableEq, Lean.ToExpr

def Brand.name : Brand → String
  | .object => "Object"
  | .array => "Array"
  | .boolean => "Boolean"
  | .date => "Date"
  | .function => "Function"
  | .generatorFunction => "GeneratorFunction"
  | .generator => "generator"

def Brand.global : String → Option Brand
  | "Object" => some .object
  | "Array" => some .array
  | "Boolean" => some .boolean
  | "Date" => some .date
  | "Function" => some .function
  | _ => none

inductive Mode where
  | ordinary | generator
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.base : Mode → Brand
  | .ordinary => .function
  | .generator => .generatorFunction

def Mode.instanceBase : Mode → Brand
  | .ordinary => .object
  | .generator => .generator

inductive Wrapper where
  | proxy | bound
  deriving Repr, Lean.ToExpr

inductive Reference where
  | global (realm : String) (kind : Brand)
  | alias (variableName : String)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | prototype (ref : Reference)
  | captured (name : String)
  deriving Repr, Lean.ToExpr

inductive Body where
  | empty | increment
  deriving Repr, Lean.ToExpr

inductive Recipe where
  | reserve | realm
  | actor (origin : String)
  | wrap (style : Wrapper) (provider base : String)
  | generator (origin : String)
  | generatorCtor (origin : String)
  | generatorProto (origin : String)
  | capture (fn : String)
  | reflect (target : Reference) (code : Body) (actor : String)
  | invoke (fn : String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (recipe : Recipe)
  | replace (x : String) (v : Literal)
  | begin (realm : String)
  | invoke (x fn : String)
  | resume (generator : String)
  | parent (x : String) (own : Bool) (expected : Expected)
  | instanceOf (x : String) (fresh : Bool) (realm : String) (brand : Brand)
  | counter (realm : String) (value : Nat)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .counter .. | .parent .. | .instanceOf .. => true
  | _ => false

def Command.creates : Command → Bool
  | .declare _ .realm => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.FunctionOrigin
