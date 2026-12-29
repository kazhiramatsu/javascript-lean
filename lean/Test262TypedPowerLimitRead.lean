import Test262TypedWithRead
import Test262TypedCtorObjectSyntax

/-!
Two source paths need the value of a power that the specification
leaves implementation-approximated. Preserve the operation in the AST.
The negative expression requires parentheses around the power.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)

abbrev Tokens := Lex.Tokens

inductive Index where
  | literal (value : Number)
  | power (negative : Bool) (delta : Nat)
  deriving Repr, Lean.ToExpr

structure Call where
  index : Index
  value : Number
  deriving Repr, Lean.ToExpr

inductive Script where
  | replace (xs : Column) (calls : List Call)
  | reserve (big : Bool)
  deriving Repr, Lean.ToExpr

namespace Read

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, '*' :: '*' :: cs =>
    scan (pos+2) false (⟨.word "**",pos,line⟩::rev) n cs
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← KeyedScan.atom line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def index : Reader Index := fun t => do
  if let some t := take [.decimal 2,.word "**",.decimal 53,.plus] t then
    let (d,t) ← TypedCallback.Read.nat t
    return (.power false d,t)
  if let some t := take [.minus,.lp,.decimal 2,.word "**",.decimal 53,.rp,.minus] t then
    let (d,t) ← TypedCallback.Read.nat t
    return (.power true d,t)
  let (x,t) ← number t
  return (.literal x,t)

def call : Reader Call := fun t => do
  let (idx,t) ← index (← take (TypedWith.Read.applyTo "arr") (← take (raises "RangeError") t))
  let (v,t) ← number (← take [.comma] t)
  return (⟨idx,v⟩,← take [.rp,.semi,.rc,.rp,.semi] t)

def calls : Nat → Tokens → Option (List Call)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take TypedWith.Read.close t then return []
    let (x,t) ← call t
    return x :: (← calls n t)

def replacement (t : Tokens) : Option Script := do
  let t ← take (TypedWith.Read.ctor "arr") (← TypedWith.Read.arrow t)
  let (xs,t) ← TypedWith.Read.array t
  return .replace xs (← calls 9 (← take [.rp,.rp,.semi] t))

def constructor (t : Tokens) : Option Script := do
  let t ← take [.lc,.word "length",.colon,.word "Math",.dot,.word "pow",.lp,
    .decimal 2,.comma,.decimal 53,.rp,.rc,.semi] (← take (binding "obj") t)
  let (big,t) ← (do
    if let some t := TypedCtorObject.Read.head false "TA" t then return (false,t)
    return (true,← TypedCtorObject.Read.head true "TA" t))
  let t ← take [.word "new",.word "TA",.lp,.word "obj",.rp,.semi,.rc,.rp,.semi]
    (← take (raises "RangeError") t)
  let [] ← TypedCtorObject.Read.ending t | none
  return .reserve big

end Read

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match Read.scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported typed power token"
  else reject "syntax" "unsupported Unicode line separator"

def parse (t : Tokens) : Option Script :=
  Read.replacement t <|> Read.constructor t
end JsProof.Test262.TypedPowerLimit
