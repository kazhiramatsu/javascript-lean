import Test262WeakLife
import ObjectDefineOwn
import Test262PrimitiveConstructGate

/-!
Reflect.construct with one explicit argument. The newTarget may be
Object, a declared ordinary constructor with an assigned prototype, or
a bound constructor with a returning or throwing prototype getter.
The reader preserves all target, arguments and observation variables.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

abbrev Tokens := WeakLife.Tokens
def lexAll := WeakLife.lexAll

inductive Getter where
  | array
  | abrupt (counter : String)
  deriving Repr, Lean.ToExpr

inductive Target where
  | builtin
  | localName (x : String)
  deriving Repr, Lean.ToExpr

structure Request where
  brand : Brand
  arg : Operand
  newTarget : Target
  deriving Repr, Lean.ToExpr

inductive Expected where
  | intrinsic (b : Brand)
  | object | array
  deriving Repr, Lean.ToExpr

inductive Command where
  | setProto (owner : String) (value : Operand)
  | bind (x : String) (g : Getter)
  | create (x : String) (r : Request)
  | raises (r : Request)
  | protoIs (x : String) (answer : Expected)
  | count (x : String) (n : Nat)
  deriving Repr, Lean.ToExpr

def Command.creates : Command → Bool
  | .create .. | .raises .. => true
  | _ => false

def Command.observes : Command → Bool
  | .protoIs .. | .count .. | .raises .. => true
  | _ => false

structure Program where
  variableName : String
  zero : Bool
  functions : List String
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (take word text Reader)
open WeakLife.Read (name brand operand close)

def functions : Nat → Reader (List String)
  | 0 => fun t => some ([],t)
  | n+1 => fun t => do
    if let some t := take [.word "function"] t then
      let (x,t) ← name t
      let (xs,t) ← functions n (← take [.lp,.rp,.lc,.rc] t)
      return (x::xs,t)
    return ([],t)

def request : Reader Request := fun t => do
  let (b,t) ← brand (← take [.word "Reflect",.dot,.word "construct",.lp] t)
  let (a,t) ← operand (← take [.comma,.lb] t)
  let t ← take [.rb,.comma] t
  if let some t := take [.word "Object",.rp] t then return (⟨b,a,.builtin⟩,t)
  let (x,t) ← name t
  return (⟨b,a,.localName x⟩,← take [.rp] t)

def expected : Reader Expected := fun t => do
  if let some t := take [.word "Object",.dot,.word "prototype"] t then return (.object,t)
  if let some t := take [.word "Array",.dot,.word "prototype"] t then return (.array,t)
  let (b,t) ← brand t
  return (.intrinsic b,← take [.dot,.word "prototype"] t)

def assertion : Reader Command := fun t => do
  let t ← take [.word "assert",.dot] t
  if let some t := take [.word "throws",.lp,.word "Test262Error",.comma,.word "function",
      .lp,.rp,.lc] t then
    let (r,t) ← request t
    return (.raises r,← close (← take [.semi,.rc] t))
  let t ← take [.word "sameValue",.lp] t
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    let (e,t) ← expected (← take [.rp,.comma] t)
    return (.protoIs x e,← close t)
  let (x,t) ← name t
  let ⟨.decimal n,_,_⟩::t ← take [.comma] t | none
  guard (n < 1000)
  return (.count x n,← close t)

def getter : Reader Getter := fun t => do
  if let some (⟨.word "Array",_,false⟩::t) := take [.word "return"] t then
    return (.array,← take [.dot,.word "prototype",.semi] t)
  let (x,t) ← name t
  let ⟨.word "new",_,false⟩::t ←
    take [.word "+=",.decimal 1,.semi,.word "throw"] t | none
  return (.abrupt x,← take [.word "Test262Error",.lp,.rp,.semi] t)

def bind : Reader Command := fun t => do
  let (x,t) ← name (← take [.word "var"] t)
  let t ← take [.eq,.word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,
      .word "null",.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,
      .word x,.comma,.str (Assignments.ascii "prototype"),.comma,.lc,.word "get",
      .colon,.word "function",.lp,.rp,.lc] t
  let (hook,t) ← getter t
  return (.bind x hook,← take [.rc,.rc,.rp,.semi] t)

def assignment : Reader Command := fun t => do
  let (x,t) ← name t
  if let some t := take [.dot,.word "prototype",.eq] t then
    let (a,t) ← operand t
    return (.setProto x a,← take [.semi] t)
  let (r,t) ← request (← take [.eq] t)
  return (.create x r,← take [.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← bind t <|> assignment t <|> assertion t
    return c::(← commands n t)

def program (t : Tokens) : Option Program := do
  let (x,t) ← name (← take [.word "var"] t)
  let zero := take [.eq,.decimal 0] t
  let (fs,t) ← functions 4 (← take [.semi] (zero.getD t))
  let body ← commands 48 t
  guard (body.any Command.creates && body.any Command.observes)
  return ⟨x,zero.isSome,fs,body⟩

end Read

def parse := Read.program
end JsProof.Test262.WeakTarget
