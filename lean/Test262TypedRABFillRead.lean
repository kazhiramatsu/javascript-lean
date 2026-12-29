import Test262TypedRABCopySyntax

/-!
The local helper performs BigInt(n) before calling fill on either of
the two BigInt families. Keep the hook position distinct from the result
of the hook so that an ordinary conversion cannot silently replace it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFill
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open IteratorResize.Read (nat)
open TypedRABCopy.Read (arrow resize)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

inductive Slot where
  | value | first | last
  deriving Repr, Lean.ToExpr, DecidableEq

structure Scenario where
  slot : Slot
  size : Nat
  value : Nat
  first : Nat
  last : Nat
  deriving Repr, Lean.ToExpr

inductive Piece where
  | helper
  | scenario (r : Scenario)
  deriving Repr, Lean.ToExpr

structure Program where
  cases : List Scenario
  deriving Repr, Lean.ToExpr

namespace Read

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "TypedArrayFillHelper",.lp,.word "ta",.comma,
    .word "n",.comma,.word "start",.comma,.word "end",.rp,.lc] t
  let t ← take [.word "if",.lp,.word "ta",.word "instanceof",.word "BigInt64Array",
    .word "||",.word "ta",.word "instanceof",.word "BigUint64Array",.rp,.lc] t
  let t ← take [.word "ta",.dot,.word "fill",.lp,.word "BigInt",.lp,.word "n",.rp] t
  let t ← take [.comma,.word "start",.comma,.word "end",.rp,.semi,.rc,
    .word "else",.lc,.word "ta",.dot,.word "fill",.lp,.word "n"] t
  take [.comma,.word "start",.comma,.word "end",.rp,.semi,.rc,.rc] t

def slots (n x : Nat) : Reader Scenario := fun t => do
  if let some t := take [.word "evil",.comma] t then
    let (a,t) ← nat t
    let (b,t) ← nat (← take [.comma] t)
    return (⟨.value,n,x,a,b⟩,t)
  let (v,t) ← nat t
  let t ← take [.comma] t
  if let some t := take [.word "evil",.comma] t then
    let (b,t) ← nat t
    return (⟨.first,n,v,x,b⟩,t)
  let (a,t) ← nat t
  return (⟨.last,n,v,a,x⟩,← take [.comma,.word "evil"] t)

def one : Reader Scenario := fun t => do
  let (4,t) ← IteratorSearch.Read.bytesFor "ctors" t | none
  let ((.fixed,true),t) ← IteratorSearch.Read.array 4 t | none
  let t ← take [.word "const",.word "evil",.eq,.lc,.word "valueOf",.colon,.lp,.rp] t
  let (n,t) ← resize (← take [.lc] (← arrow t))
  let ⟨.decimal x,_,false⟩::t ← take [.word "return"] t | none
  guard (x ≤ 4096)
  let t ← take [.semi,.rc,.rc,.semi,.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] t
  let t ← take [.lc,.word "TypedArrayFillHelper",.lp,.word "fixedLength",.comma] (← arrow t)
  let (r,t) ← slots n x t
  return (r,← take [.rp,.semi,.rc,.rp,.semi,.rc] t)

def many : Nat → Tokens → Option (List Scenario)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← one t
    return r::(← many n t)

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  if let some [] := Read.helper ts then return .helper
  let (r,[]) ← Read.one ts | none
  return .scenario r

def casesOf : List Piece → Option (List Scenario)
  | [] => some []
  | .helper::_ => none
  | .scenario x::xs => do return x::(← casesOf xs)

def grouped : List Piece → Option Program
  | .helper::more => do return ⟨← casesOf more⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let t ← Read.helper ts
  return ⟨← Read.many t.length t⟩
end JsProof.Test262.TypedRABFill
