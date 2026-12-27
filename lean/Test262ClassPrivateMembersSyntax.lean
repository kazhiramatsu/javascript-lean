import Test262ClassPrivateOrderSyntax
import ObjectLegacyAccessorOrdinary

/-!
Class expressions and declarations with one private getter, method
or setter. An optional computed public field with the same spelling
remains a string key. All assertion arguments and private operations
are retained separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ClassPrivateOrder.lexAll
abbrev World := Classes.Store

inductive Member where
  | getter (v : Datum)
  | method (v : Datum)
  | setter
  deriving Repr, Lean.ToExpr

def Member.checkName : Member → String
  | .getter _ => "checkPrivateGetter"
  | .method _ => "checkPrivateMethod"
  | .setter => "checkPrivateSetter"

inductive Observer where
  | own
  | has
  | legacy (side : Side)
  | read
  deriving Repr, Lean.ToExpr

structure Assertion where
  op : Observer
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  expression : Bool
  member : Member
  computed : Option Datum
  checks : List Assertion
  argument : Option Datum
  expected : Datum
  returned : Datum
  result : Datum
  deriving Repr, Lean.ToExpr

def name := key "#m"
def backing := key "_v"

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassDefault.Read (same)
open ObjectBox.Read (assertionEnd)

def literal (t : Tokens) : Option (Datum × Tokens) := do
  let (.primitive d,t) ← ObjectBox.Read.literal t | none
  return (d,t)

def fixed (t : Tokens) : Option Tokens := do
  let (k,t) ← stringKey t
  guard (decide (k = name))
  return t

def start (t : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "class",.word "C",.lc] t then return (false,t)
  return (true,← take [.word "var",.word "C",.eq,.word "class",.lc] t)

def returned (t : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "return"] t
  sameLine t
  let (d,t) ← literal t
  return (d,← take [.semi,.rc] t)

def member (t : Tokens) : Option (Member × Tokens) := do
  if let some t := take [.word "set",.word "#",.word "m",.lp,.word "v",.rp,.lc] t then
    return (.setter,← take [.word "this",.dot,.word "_v",.eq,.word "v",.semi,.rc] t)
  let getter := take [.word "get"] t
  let (v,t) ← returned (← take [.word "#",.word "m",.lp,.rp,.lc] (getter.getD t))
  return (if getter.isSome then .getter v else .method v,t)

def computed (t : Tokens) : Option (Option Datum × Tokens) := do
  if let some t := take [.lb] t then
    let (d,t) ← literal (← take [.rb,.eq] (← fixed t))
    return (some d,← take [.semi] t)
  return (none,t)

def observe (t : Tokens) : Option (Observer × Tokens) := do
  if let some t := fixed t then return (.has,← take [.word "in",.word "this"] t)
  let t ← take [.word "this"] t
  if let some t := take [.lb] t then return (.read,← take [.rb] (← fixed t))
  let (fn,t) ← word (← take [.dot] t)
  let op ← match fn with
    | "hasOwnProperty" => some Observer.own
    | "__lookupGetter__" => some (.legacy .getter)
    | "__lookupSetter__" => some (.legacy .setter)
    | _ => none
  return (op,← take [.rp] (← fixed (← take [.lp] t)))

def expected (t : Tokens) : Option (Datum × Tokens) := do
  let (d,t) ← literal (← take [.comma] t)
  return (d,← assertionEnd t)

def assertion (t : Tokens) : Option (Assertion × Tokens) := do
  let (op,t) ← observe (← same t)
  let (d,t) ← expected t
  return (⟨op,d⟩,t)

def assertions : Nat → Tokens → Option (List Assertion × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some (a,rest) := assertion t then
      let (as,t) ← assertions n rest
      return (a::as,t)
    return ([],t)
end Read
end JsProof.Test262.ClassPrivateMembers
