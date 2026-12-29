import Test262TypedRABSpeciesRead

/-!
The callback reads a live value, pushes the Number-normalized
result and chooses its typed zero from the receiver. A newline after
return or before the arrow would change or invalidate this program.
Separate the shared callback definition from each complete loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABMapSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open IteratorResize.Read (width)
open TypedRABSpecies.Read (cls enable tracking resized)
open Assignments (ascii)
abbrev Tokens := Lex.Tokens
def lexAll := TypedRABSpecies.lexAll

structure Scenario where
  fixed : Bool
  write : Bool
  size : Nat
  expected : List Datum
  deriving Repr, Lean.ToExpr

inductive Piece where
  | header
  | run (s : Scenario)
  deriving Repr, Lean.ToExpr

structure Program where
  loops : List Scenario
  deriving Repr, Lean.ToExpr

namespace Read

def header (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "CollectWithUndefined",.lp,.word "values",.rp,
    .lc,.word "return"] t
  let ⟨.lp,_,false⟩::t := t | none
  let ⟨.word "=>",_,false⟩::t ← take [.word "n",.comma,.word "ix",.comma,.word "ta",.rp] t | none
  let t ← take [.lc,.word "if",.lp,.word "typeof",.word "n",.word "==",
    .str (ascii "bigint"),.rp,.lc] t
  let t ← take [.word "values",.dot,.word "push",.lp,.word "Number",.lp,.word "n",
    .rp,.rp,.semi,.rc,.word "else",.lc] t
  let t ← take [.word "values",.dot,.word "push",.lp,.word "n",.rp,.semi,.rc] t
  let t ← take [.word "if",.lp,.word "ta",.word "instanceof",.word "BigInt64Array",
    .word "||",.word "ta",.word "instanceof",.word "BigUint64Array",.rp,
    .lc,.word "return"] t
  let ⟨.bigint 0,_,false⟩::t := t | none
  let ⟨.decimal 0,_,false⟩::t ← take [.semi,.rc,.word "return"] t | none
  take [.semi,.rc,.rc] t

def linear (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "taWrite",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.rp,.semi] t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",.decimal 4,.semi,.word "++",.word "i",.rp,.lc] t
  let t ← take [.word "taWrite",.lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp] t
  take [.word "taWrite",.comma,.word "i",.rp,.semi,.rc] t

def view : Reader Bool := fun t => do
  if let some t := tracking t then return (false,t)
  let t ← take [.word "const",.word "fixedLength",.eq,.word "new",.word "MyArray",.lp] t
  return (true,← take [.word "rab",.comma,.decimal 0,.comma,.decimal 4,.rp,.semi] t)

def one : Reader Scenario := fun t => do
  let (4,t) ← IteratorSearch.Read.bytesFor "ctors" t | none
  let initial := linear t
  let (size,t) ← cls "ctor" width (initial.getD t)
  let (fixed,t) ← view t
  let t ← take [.word "const",.word "values",.eq,.lb,.rb,.semi] (← enable t)
  let name := if fixed then "fixedLength" else "lengthTracking"
  let t ← take [.word name,.dot,.word "map",.lp,.word "CollectWithUndefined",.lp,
    .word "values",.rp,.rp,.semi] t
  let (vs,t) ← IteratorResizeCallback.Read.values t
  return (⟨fixed,initial.isSome,size,vs⟩,← take [.rc] (← resized width size t))

def loops : Nat → Tokens → Option (List Scenario)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← loops n t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  if let some [] := Read.header ts then return .header
  let (p,[]) ← Read.one ts | none
  return .run p

def rows : List Piece → Option (List Scenario)
  | [] => some []
  | .header::_ => none
  | .run x::xs => do return x::(← rows xs)

def grouped : List Piece → Option Program
  | .header::xs => do return ⟨← rows xs⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let t ← Read.header ts
  return ⟨← Read.loops t.length t⟩
end JsProof.Test262.TypedRABMapSpecies
