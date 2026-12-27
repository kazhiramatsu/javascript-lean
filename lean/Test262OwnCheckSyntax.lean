import Test262ProxyCallStore
import ObjectExoticPrimitive
import ObjectDefineOwn

/-!
Static and prototype own-property probes. Keep the receiver distinct from the key,
including in borrowed calls. A closure can mutate a counter or a receiver field
before returning a primitive or throwing an instance of the pinned harness error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProtoRealm.lexAll

inductive API where
  | hasOwn | hasOwnProperty | propertyIsEnumerable
  deriving Repr, DecidableEq, Lean.ToExpr

def API.name : API → String
  | .hasOwn => "hasOwn"
  | .hasOwnProperty => "hasOwnProperty"
  | .propertyIsEnumerable => "propertyIsEnumerable"

inductive Atom where
  | literal (value : V)
  | ref (name : String)
  deriving Repr, Lean.ToExpr

inductive Effect where
  | none
  | increment (slot : String)
  | remember (k : Key) (value : Atom)
  deriving Repr, Lean.ToExpr

inductive Exit where
  | returns (value : Atom)
  | raises
  deriving Repr, Lean.ToExpr

structure Closure where
  formal : Option String
  effect : Effect
  exit : Exit
  deriving Repr, Lean.ToExpr

inductive Init where
  | value (v : V)
  | function (body : Closure)
  deriving Repr, Lean.ToExpr

inductive Element where
  | field (k : Key) (v : Init)
  | getter (k : Key) (body : Closure)
  | setter (k : Key) (body : Closure)
  deriving Repr, Lean.ToExpr

inductive Intro where
  | value (v : V)
  | symbol
  | record (items : List Element)
  | child (base : String)
  deriving Repr, Lean.ToExpr

inductive Target where
  | variable (name : String)
  | nullish (isNull : Bool)
  | objectCtor
  | objectProto
  | method (api : API)
  deriving Repr, Lean.ToExpr

inductive Site where
  | staticCall | direct | borrowed
  deriving Repr, Lean.ToExpr

structure Query where
  api : API
  site : Site
  receiver : Target
  input : Atom
  deriving Repr, Lean.ToExpr

inductive Term where
  | question (q : Query) (negations : Nat)
  | methodType (target : Target) (api : API)
  | property (api : API) (k : Key)
  | ref (name : String)
  | field (obj : String) (k : Key)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (v : Intro)
  | define (x : String) (k : Key) (attrs : List (String × Init))
  | writeSymbol (x : String) (symbol : Option String) (v : Init)
  | truth (actual : Term)
  | same (actual : Term) (expected : V)
  | throws (harness : Bool) (q : Query)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .truth .. | .same .. | .throws .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.OwnCheck
