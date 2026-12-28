import ObjectArrayOutputSlots
import Test262ArrayHolderObserve
import ObjectForInExact
import Test262IntrinsicOwnMaterialize

/-!
A narrow extension of the iterator token stream. Keep compound
assignment atomic. Slash is division only in the arithmetic expression.
The grammar never admits regexp or arbitrary expression statements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open Compound.ArithmeticNumber (sum product quotient remainder)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
abbrev Entry := Nat × Datum

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '+','='::rest => some (.word "+=",2,rest)
  | '/','='::_ | '%','='::_ => none
  | '/',rest => some (.word "/",1,rest)
  | '%',rest => some (.word "%",1,rest)
  | _,_ => IteratorStream.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← punctuation line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported array output token"
  else reject "syntax" "unsupported Unicode line separator"

theorem compound (line : Bool) (cs : List Char) :
    punctuation line '+' ('='::cs) = some (.word "+=",2,cs) ∧
    punctuation line '/' ('='::cs) = none ∧ punctuation line '%' ('='::cs) = none :=
  ⟨rfl,rfl,rfl⟩

inductive Response where
  | constant (v : Datum)
  | array (n : Nat)
  | modulo (n : Nat) (left right : Bool)
  | formula (n a b c : Nat)
  deriving Lean.ToExpr, Repr

inductive Input where
  | ordinary (n : Nat) (pairs : List Entry)
  | items (xs : IteratorCells.Elements)
  deriving Lean.ToExpr, Repr

structure Flags where
  value : Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr, Repr

inductive Goal where
  | slots (n : Nat) (checks : List Entry)
  | change (k delta : Nat)
  | remove (k : Nat)
  | descriptor (minimum k : Nat) (flags : Flags)
  | loop (k : Text)
  deriving Lean.ToExpr, Repr

structure Program where
  body : Response
  input : Input
  method : Method
  goal : Goal
  deriving Lean.ToExpr, Repr
end JsProof.Test262.ArrayCreated
