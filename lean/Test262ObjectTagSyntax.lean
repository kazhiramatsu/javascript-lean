import ObjectTagEffects
import Test262ObjectLineage
import Test262PrimitiveSurface
import ObjectDefineProperty

/-!
Complete Scripts for Object.prototype.toString. The tag, the reference
to the method, the operands and the expected answer have separate syntax.
The sole admitted regexp literal is a complete /./ atom.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
abbrev Tokens := Runtime.Tokens

namespace Scanner
open ObjectBox.Scanner (emit numeric)
def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (tokens,tail) ← numeric c cs
      return emit line tokens (← scan fuel false tail)
    if let ('/','.'::'/'::tail) := (c,cs) then
      guard (!tail.head?.any idPart)
      return ⟨.word "#regexp",line⟩ :: (← scan fuel false tail)
    let (p,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel p.after tail
    return p.emit line more

end Scanner

def lexAll (s : String) : Result Tokens :=
  match Scanner.scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported object tag expression"
  | some ts => .ok ts

inductive Native where
  | object | boolean | number | string | symbol | bigint | function | array
  | date | regexp | error | map | set | weakMap | weakSet | promise
  deriving Repr, Lean.ToExpr, DecidableEq

def native : String → Option Native
  | "Object" => some .object
  | "Boolean" => some .boolean
  | "Number" => some .number
  | "String" => some .string
  | "Symbol" => some .symbol
  | "BigInt" => some .bigint
  | "Function" => some .function
  | "Array" => some .array
  | "Date" => some .date
  | "RegExp" => some .regexp
  | "Error" => some .error
  | "Map" => some .map
  | "Set" => some .set
  | "WeakMap" => some .weakMap
  | "WeakSet" => some .weakSet
  | "Promise" => some .promise
  | _ => none

inductive Lambda where
  | ordinary | arrow | generator | asyncFn | parameter (result : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Getter where
  | fail | blank | wrapped (text : Text)
  deriving Repr, Lean.ToExpr

inductive Field where
  | proxy | constructor | prototype
  deriving Repr, Lean.ToExpr

def Field.name : Field → String
  | .proxy => "proxy"
  | .constructor => "constructor"
  | .prototype => "prototype"

inductive Expr where
  | literal (v : V)
  | slot (x : String)
  | prototype (n : Native)
  | math | json | intrinsic | tagSymbol
  | blank | emptyArray | regexp | arguments
  | function (kind : Lambda)
  | withMethod (result : Text)
  | poisoned
  | build (newTarget : Bool) (ctor : Native) (input : Option Expr)
  | proxy (target : Expr)
  | revocable (target : Expr) (duringGet : Option String)
  | ownParent (input : Expr)
  | field (input : Expr) (k : Field)
  | generator (x : String)
  | iterator (input : Expr)
  deriving Repr, Lean.ToExpr

inductive Attribute where
  | data (v : Expr)
  | getter (body : Getter)
  deriving Repr, Lean.ToExpr

inductive Target where
  | direct
  | builtin
  | alias (x : String)
  deriving Repr, Lean.ToExpr

structure Call where
  method : Target
  receiver : Expr
  deriving Repr, Lean.ToExpr

inductive Term where
  | invoke (action : Call)
  | value (e : Expr)
  | hasPrototype
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (lexical : Bool) (x : String) (init : Option Expr)
  | assign (x : String) (rhs : Expr)
  | install (base : Expr) (configurable : Option Bool) (attr : Attribute)
  | put (base rhs : Expr)
  | remove (base : Expr)
  | revoke (x : String)
  | same (x y : Term)
  | throws (testError : Bool) (action : Call)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def binding (s : String) := s == "toString" ||
  (Realm.scriptIdentifier s && s != "isConstructor" && s != "allowProxyTraps")
end JsProof.Test262.ObjectTag
