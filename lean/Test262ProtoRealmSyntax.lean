import Test262GeneratorMetaSyntax
import Test262RuntimeLex
import Test262Source
import ValueDomain

/-!
A constructor profile for prototype identity across one fresh host realm.
Source names, bound targets, input forms and expected prototype
expressions are represented independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens

def lexAll (s : String) : Result Tokens :=
  match Runtime.Lex.scan false (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported construction token"

inductive Intrinsic where
  | object
  | function
  | generatorFunction
  | array
  | arrayBuffer
  | sharedArrayBuffer
  | dataView
  | boolean
  | string
  | number
  | date
  | regExp
  | map
  | setObject
  | weakMap
  | weakSet
  | weakRef
  | finalizationRegistry
  | promise
  | iterator
  | error
  | evalError
  | rangeError
  | referenceError
  | syntaxError
  | typeError
  | uriError
  | aggregateError
  deriving Repr, DecidableEq, Lean.ToExpr

def Intrinsic.name : Intrinsic → String
  | .object => "Object"
  | .function => "Function"
  | .generatorFunction => "GeneratorFunction"
  | .array => "Array"
  | .arrayBuffer => "ArrayBuffer"
  | .sharedArrayBuffer => "SharedArrayBuffer"
  | .dataView => "DataView"
  | .boolean => "Boolean"
  | .string => "String"
  | .number => "Number"
  | .date => "Date"
  | .regExp => "RegExp"
  | .map => "Map"
  | .setObject => "Set"
  | .weakMap => "WeakMap"
  | .weakSet => "WeakSet"
  | .weakRef => "WeakRef"
  | .finalizationRegistry => "FinalizationRegistry"
  | .promise => "Promise"
  | .iterator => "Iterator"
  | .error => "Error"
  | .evalError => "EvalError"
  | .rangeError => "RangeError"
  | .referenceError => "ReferenceError"
  | .syntaxError => "SyntaxError"
  | .typeError => "TypeError"
  | .uriError => "URIError"
  | .aggregateError => "AggregateError"

-- GeneratorFunction is reached by reflection, never by assuming a global.
def Intrinsic.global : String → Option Intrinsic
  | "Object" => some .object
  | "Function" => some .function
  | "Array" => some .array
  | "ArrayBuffer" => some .arrayBuffer
  | "SharedArrayBuffer" => some .sharedArrayBuffer
  | "DataView" => some .dataView
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Number" => some .number
  | "Date" => some .date
  | "RegExp" => some .regExp
  | "Map" => some .map
  | "Set" => some .setObject
  | "WeakMap" => some .weakMap
  | "WeakSet" => some .weakSet
  | "WeakRef" => some .weakRef
  | "FinalizationRegistry" => some .finalizationRegistry
  | "Promise" => some .promise
  | "Iterator" => some .iterator
  | "Error" => some .error
  | "EvalError" => some .evalError
  | "RangeError" => some .rangeError
  | "ReferenceError" => some .referenceError
  | "SyntaxError" => some .syntaxError
  | "TypeError" => some .typeError
  | "URIError" => some .uriError
  | "AggregateError" => some .aggregateError
  | _ => none

inductive Origin where
  | current | foreign
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Source where
  | current | globalOf (realm : String)
  deriving Repr, Lean.ToExpr

inductive Argument where
  | empty
  | length (n : Nat)
  | strings (x y : Text)
  | yearMonth (y m : Nat)
  | emptyArray
  | emptyObject
  | executor
  | callback (x : String)
  | view (buffer : String)
  deriving Repr, Lean.ToExpr

inductive Operation where
  | reflect (target : String) (args : Argument)
  | fromEmpty
  | ofThree (x y z : Nat)
  deriving Repr, Lean.ToExpr

inductive Input where
  | literal (v : Literal)
  | symbol
  | object
  deriving Repr, Lean.ToExpr

inductive Expected where
  | intrinsic (origin : Source) (x : String)
  | selected (actor : String)
  deriving Repr, Lean.ToExpr

inductive Aux where
  | reserve
  | buffer (shared : Bool)
  | cleanup
  | bound
  | proxy
  | generator (source : Source)
  deriving Repr, Lean.ToExpr

inductive Destination where
  | create (lexical : Bool)
  | overwrite
  deriving Repr, Lean.ToExpr

inductive Command where
  | realm (x : String) (lexical : Bool)
  | actor (x : String) (lexical : Bool) (source : Source)
  | aux (x : String) (lexical : Bool) (item : Aux)
  | assign (x : String) (v : Input)
  | compare (dest : Destination) (x : String) (action : Operation)
      (actor : String) (observed : String) (expected : Expected)
  deriving Repr, Lean.ToExpr

def Command.compares : Command → Bool
  | .compare .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ProtoRealm
