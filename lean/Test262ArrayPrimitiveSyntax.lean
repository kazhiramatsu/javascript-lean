import Test262ArraySizeRealm
import ObjectArrayWrite
import ObjectTagBound
import Test262NumberText

/-!
Array index conversion and array length conversion use opposite
preferred types. A single reader checks a complete sequence of trials.
Every trial starts by replacing x with a fresh, empty array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArraySize.lexAll

inductive Body where
  | nat (n : Nat)
  | object
  | fail (msg : Text)
  deriving Repr, Lean.ToExpr

structure Methods where
  value : Option Body
  string : Option Body
  deriving Repr, Lean.ToExpr

inductive Operation where
  | assignLength
  | assignKey (v : Datum)
  | readKey
  deriving Repr, Lean.ToExpr

inductive Claim where
  | observed (name : Text) (value : Datum) (excluded : Option Text)
  | caught (msg : Text)
  | typeError
  deriving Repr, Lean.ToExpr

structure Trial where
  methods : Methods
  action : Operation
  claim : Claim
  deriving Repr, Lean.ToExpr

structure Program where
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read

def endLine (t : Tokens) : Option Tokens :=
  match t with
  | ⟨.word _,_,true⟩::_ => some t
  | ⟨.semi,_,_⟩::tail => some tail
  | _ => none

theorem same_line (w : String) (i : Nat) (tail : Tokens) :
    endLine (⟨.word w,i,false⟩::tail) = none := rfl

def returned : Reader Body
  | ⟨.lc,_,false⟩::t => do return (.object,← take [.rc] t)
  | ⟨.decimal n,_,false⟩::t => do
    guard (n < 10)
    return (.nat n,t)
  | _ => none

theorem no_newline (k : Lex.Kind) (i : Nat) (t : Tokens) :
    returned (⟨k,i,true⟩::t) = none := by cases k <;> rfl

def body : Reader Body
  | ⟨.word "return",_,_⟩::t => returned t
  | ⟨.word "throw",_,_⟩::⟨.text msg,_,false⟩::t => some (.fail msg,t)
  | _ => none

def methodOf (name : String) : Reader Body := fun t => do
  let (b,t) ← body (← take [.word name,.colon,.word "function",.lp,.rp,.lc] t)
  let t := (take [.semi] t).getD t
  return (b,← take [.rc] t)

def pair : Reader Methods := fun t => do
  if let some (v,t) := methodOf "valueOf" t then
    if let some t := take [.comma] t then
      let (s,t) ← methodOf "toString" t
      return (⟨some v,some s⟩,t)
    return (⟨some v,none⟩,t)
  let (s,t) ← methodOf "toString" t
  return (⟨none,some s⟩,t)

def methods : Reader Methods := fun t => do
  let (m,t) ← pair (← take [.lc] t)
  return (m,← endLine (← take [.rc] t))

def length : Parts := [.word "x",.dot,.word "length"]
def index : Parts := [.word "x",.lb,.word "object",.rb]

def expression : Reader (Methods × Operation) := fun t => do
  if let some t := take (length ++ [.eq]) t then
    let (m,t) ← methods t
    return ((m,.assignLength),t)
  let (m,t) ← methods (← take [.word "var",.word "object",.eq] t)
  let t ← take index t
  if let some t := take [.eq] t then
    let (v,t) ← datum t
    return ((m,.assignKey v),← take [.semi] t)
  return ((m,.readKey),← take [.semi] t)

end Read
end JsProof.Test262.ArrayPrimitive
