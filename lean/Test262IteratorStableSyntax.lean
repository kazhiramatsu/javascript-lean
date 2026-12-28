import Test262IteratorRegrow
import Test262IteratorResizeCallback
import Test262IteratorFragments

/-!
A constructor loop creates four views of one backing store. Commands
can resize, rewrite any valid run of small integer cells, or observe the
current state through a borrowed method. Local helper declarations are
scoped to the loop body and must precede all observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '%','='::_ | '|','|'::'='::_ | '&','&'::'='::_ => none
  | '%',_ => some (.word "%",1,cs)
  | '|','|'::rest => some (.word "||",2,rest)
  | '&','&'::rest => some (.word "&&",2,rest)
  | '=','='::'='::_ | '!','='::'='::_ => IteratorStream.punctuation line c cs
  | '=','='::rest => some (.word "==",2,rest)
  | '!','='::rest => some (.word "!=",2,rest)
  | _,_ => IteratorStream.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← punctuation line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported typed-array callback token"
  else reject "syntax" "unsupported Unicode line separator"


structure Setup where
  initial : Nat
  views : Views
  deriving Repr, Lean.ToExpr

inductive Rule where
  | doubled
  | linear
  | constant (n : Nat)
  deriving Repr, Lean.ToExpr

structure Write where
  start : Nat
  count : Option Nat
  rule : Rule
  deriving Repr, Lean.ToExpr

inductive Mutation where
  | resize (size : Nat)
  | fill (write : Write)
  deriving Repr, Lean.ToExpr

inductive Action (α : Type) where
  | mutate (m : Mutation)
  | observe (q : α)
  deriving Repr, Lean.ToExpr

inductive Part (δ α : Type) where
  | setup (s : Setup)
  | decl (d : δ)
  | stmt (a : Action α)
  | close
  deriving Repr, Lean.ToExpr

structure Module (δ α : Type) where
  setup : Setup
  declarations : List δ
  actions : List (Action α)
  deriving Repr, Lean.ToExpr

namespace Read

def setup : Reader Setup := fun t => do
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take IteratorResize.Read.loop t)
  let (n,t) ← IteratorResize.Read.width t
  let (limit,t) ← IteratorResize.Read.width (← take [.comma] t)
  guard (limit = 8)
  let (vs,t) ← IteratorRegrow.Read.views (← take [.rp,.semi] t)
  return (⟨n,vs⟩,← take [.word "const",.word "taWrite",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.rp,.semi] t)

def rule : Reader Rule := fun t => do
  if let some t := take [.decimal 2,.word "*",.word "i"] t then return (.doubled,t)
  if let some t := take [.word "i"] t then return (.linear,t)
  let (n,t) ← nat t
  return (.constant n,t)

def loop : Reader Write := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,.word "i",
    .word "<"] t
  let (count,t) ← match take [.word "taWrite",.dot,.word "length"] t with
    | some ts => some (none,ts)
    | none => do
      let (n,t) ← nat t
      pure (some n,t)
  let (r,t) ← rule (← take [.semi,.word "++",.word "i",.rp,.lc,.word "taWrite",.lb,
    .word "i",.rb,.eq,.word "MayNeedBigInt",.lp,.word "taWrite",.comma] t)
  return (⟨0,count,r⟩,← take [.rp,.semi,.rc] t)

def mutation : Reader Mutation := fun t => do
  if let some t := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,t) ← IteratorResize.Read.width t
    return (.resize n,← take [.rp,.semi] t)
  if let some t := take [.word "taWrite",.lb] t then
    let (i,t) ← nat t
    let (n,t) ← nat (← take [.rb,.eq,.word "MayNeedBigInt",.lp,.word "taWrite",.comma] t)
    return (.fill ⟨i,some 1,.constant n⟩,← take [.rp,.semi] t)
  let (w,t) ← loop t
  return (.fill w,t)

end Read
end JsProof.Test262.IteratorStable
