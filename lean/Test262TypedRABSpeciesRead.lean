import Test262IteratorSearchSyntax

/-!
Class syntax shared by the constructor roster and a cross-width block.
The false switch covers the first construction alone. A later species
call enters the same constructor with the switch set to true.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open IteratorResize.Read (nat width)
open IteratorResizeCallback.Read (items same compare)
open DataViews (Bytes)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

inductive Args where
  | full
  | pair (lo hi : Number)
  deriving Lean.ToExpr

structure Scenario where
  n : Nat
  write : Option Nat
  next : Nat
  fixed : Bool
  args : Args
  result : Option (List Datum)
  deriving Lean.ToExpr

structure Cross where
  next : Nat
  before : List Datum
  after : List Datum
  deriving Lean.ToExpr

inductive Piece where
  | loop (s : Scenario)
  | half (s : Cross)
  deriving Lean.ToExpr

structure Program where
  cases : List Piece
  deriving Lean.ToExpr

namespace Read

def writes (base : String) (n : Nat) : Reader Nat := fun t => do
  let t ← take [.word "const",.word "taWrite",.eq,.word "new",.word base,
    .lp,.word "rab",.rp,.semi] t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi] t
  let t ← take [.word "i",.word "<",.decimal n,.semi,.word "++",.word "i",.rp,.lc] t
  let t ← take [.word "taWrite",.lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,
    .word "taWrite",.comma] t
  let (x,t) ← nat t
  return (x,← take [.rp,.semi,.rc] t)

def cls (base : String) (size : Reader Nat) : Reader Nat := fun t => do
  let t ← take [.word "let",.word "resizeWhenConstructorCalled",.eq,.word "false",.semi] t
  let t ← take [.word "class",.word "MyArray",.word "extends",.word base,.lc] t
  let t ← take [.word "constructor",.lp,.word "...",.word "params",.rp,.lc] t
  let t ← take [.word "super",.lp,.word "...",.word "params",.rp,.semi] t
  let t ← take [.word "if",.lp,.word "resizeWhenConstructorCalled",.rp,.lc] t
  let (n,t) ← size (← take [.word "rab",.dot,.word "resize",.lp] t)
  return (n,← take [.rp,.semi,.rc,.rc,.rc,.semi] t)

def tracking := take [.word "const",.word "lengthTracking",.eq,.word "new",
  .word "MyArray",.lp,.word "rab",.rp,.semi]
def enable := take [.word "resizeWhenConstructorCalled",.eq,.word "true",.semi]
def invoke := take [.word "const",.word "a",.eq,.word "lengthTracking",.dot,.word "slice",.lp]

def args : Reader Args := fun t => do
  if let some t := take [.rp,.semi] t then return (.full,t)
  let (x,t) ← number t
  let (y,t) ← number (← take [.comma] t)
  return (.pair x y,← take [.rp,.semi] t)

def resized (size : Reader Nat) (n : Nat) (t : Tokens) : Option Tokens := do
  let (k,t) ← size (← take [.word "rab",.dot,.word "byteLength",.comma] (← same t))
  guard (k = n)
  take [.rp,.semi] t

def length : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "a",.dot,.word "length",.comma] (← same t))
  return (n,← take [.rp,.semi] t)

def values (id : String) : Reader (List Datum) := fun t => do
  let t ← take [.word "ToNumbers",.lp,.word id,.rp,.comma,.lb] (← compare t)
  let (xs,t) ← items 9 t
  return (xs,← take [.rp,.semi] t)

def loop : Reader Piece := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let (write,t) := match writes "ctor" n t with
    | some (x,rest) => (some x,rest)
    | none => (none,t)
  let (k,t) ← cls "ctor" width t
  if let some t := tracking t then
    let (a,t) ← args (← invoke (← enable t))
    let (len,t) ← length (← resized width k t)
    let (xs,t) ← values "a" t
    guard (xs.length = len)
    return (.loop ⟨n,write,k,false,a,some xs⟩,← take [.rc] t)
  let t ← take [.word "const",.word "fixedLength",.eq,.word "new",.word "MyArray",.lp] t
  let t ← take [.word "rab",.comma,.decimal 0,.comma,.decimal n,.rp,.semi] t
  let t ← take IteratorResize.Read.throwing (← enable t)
  let (a,t) ← args (← take [.word "fixedLength",.dot,.word "slice",.lp] t)
  let t ← resized width k (← take [.rc,.rp,.semi] t)
  return (.loop ⟨n,write,k,true,a,none⟩,← take [.rc] t)

end Read
end JsProof.Test262.TypedRABSpecies
