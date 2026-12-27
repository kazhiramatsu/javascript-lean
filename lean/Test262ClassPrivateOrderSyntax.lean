import Test262ClassStampConstruct
import Test262ClassError
import Test262ClassDefaultSyntax
import Test262CompoundPrivateSlots
import ObjectAssignment
import ObjectAssignmentClose
import ObjectCopyData
import ObjectEnumerateOrdinary

/-!
Private-field assignment syntax. Dots for rest are one lexical unit.
A hash must be immediately followed by the start of an identifier.
Integer and BigInt literals use the existing bounded numeric scanner.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

abbrev Tokens := Runtime.Tokens
abbrev World := Classes.Store

inductive Pattern where
  | iterate | enumerate | element | property
  deriving Repr, Lean.ToExpr

inductive Subject where
  | early
  | poison
  | stamp (value : Text)
  | single (mode : Pattern) (n : Nat)
  | rest (array : Bool)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | reference | harness | type
  | stored (value : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  subject : Subject
  expected : Expected
  deriving Repr, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'.'::'.'::'.'::tail => do
    return ⟨.word "...",line⟩ :: (← scan n false tail)
  | n+1,line,'#'::tail => do
    guard (tail.head?.any idStart)
    return ⟨.word "#",line⟩ :: (← scan n false tail)
  | n+1,line,c::rest => do
    if digit c then
      let (tokens,tail) ← ObjectBox.Scanner.numeric c rest
      return ObjectBox.Scanner.emit line tokens (← scan n false tail)
    let (part,tail) ← Runtime.Lex.read false line c rest
    return part.emit line (← scan n part.after tail)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported private field pattern"
  | some t => .ok t
end JsProof.Test262.ClassPrivateOrder
