import Test262IteratorResizeEditInvoke

/-!
Retain the complete helper bodies. Rest spread is a single token and
arrows reject a line terminator. The only division admitted by this
reader is byteLength / BYTES_PER_ELEMENT.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/','='::_ => none
  | '/',_ => some (.word "/",1,cs)
  | _,_ => IteratorStable.punctuation line c cs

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
    | none => reject "syntax" "unsupported typed-array update token"
  else reject "syntax" "unsupported Unicode line separator"



inductive Mode where
  | copy | fill | reverse
  deriving Lean.ToExpr, Repr, DecidableEq

structure Context where
  mode : Mode
  setup : Setup
  deriving Lean.ToExpr, Repr

namespace Read

def call (method : String) : Parts :=
  [.word "Array",.dot,.word "prototype",.dot,.word method,.dot,.word "call",.lp]

def rest (t : Tokens) : Option Tokens := do
  let args : Parts := [.word "ta",.comma,.word "...",.word "rest",.rp]
  let ⟨.word "=>",_,false⟩::t ← take ([.word "const",.word "ArrayCopyWithinHelper",
    .eq,.lp] ++ args) t | none
  take ([.lc] ++ call "copyWithin" ++ args ++ [.semi,.rc,.semi]) t

def reader : Parts := [.word "function",.word "ReadDataFromBuffer",.lp,.word "ab",
  .comma,.word "ctor",.rp,.lc,.word "let",.word "result",.eq,.lb,.rb,.semi,
  .word "const",.word "ta",.eq,.word "new",.word "ctor",.lp,.word "ab",.comma,
  .decimal 0,.comma,.word "ab",.dot,.word "byteLength",.word "/",.word "ctor",.dot,
  .word "BYTES_PER_ELEMENT",.rp,.semi,.word "for",.lp,.word "let",.word "item",
  .word "of",.word "ta",.rp,.lc,.word "result",.dot,.word "push",.lp,.word "Number",
  .lp,.word "item",.rp,.rp,.semi,.rc,.word "return",.word "result",.semi,.rc]

def fillCall (big : Bool) : Parts :=
  call "fill" ++ [.word "ta",.comma] ++
    (if big then [.word "BigInt",.lp,.word "n",.rp] else [.word "n"]) ++
    [.comma,.word "start",.comma,.word "end",.rp,.semi]

def helpers := reader ++
  [.word "function",.word "ArrayFillHelper",.lp,.word "ta",.comma,.word "n",.comma,
   .word "start",.comma,.word "end",.rp,.lc,.word "if",.lp,.word "ta",.word "instanceof",
   .word "BigInt64Array",.word "||",.word "ta",.word "instanceof",.word "BigUint64Array",.rp,
   .lc] ++ fillCall true ++ [.rc,.word "else",.lc] ++ fillCall false ++ [.rc,.rc]

def writer : Parts :=
  [.word "const",.word "wholeArrayView",.eq,.word "new",.word "ctor",.lp,.word "rab",
   .rp,.semi,.word "function",.word "WriteData",.lp,.rp,.lc,.word "for",.lp,
   .word "let",.word "i",.eq,.decimal 0,.semi,.word "i",.word "<",.word "wholeArrayView",
   .dot,.word "length",.semi,.word "++",.word "i",.rp,.lc,.word "wholeArrayView",
   .lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,.word "wholeArrayView",.comma,
   .decimal 2,.word "*",.word "i",.rp,.semi,.rc,.rc]

def setup : Reader Context := fun t => do
  if let some t := rest t then
    let (s,t) ← IteratorStable.Read.setup t
    return (⟨.copy,s⟩,t)
  let fill := take helpers t
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take IteratorResize.Read.loop (fill.getD t))
  let (n,t) ← width t
  let (max,t) ← width (← take [.comma] t)
  guard (max = 8)
  let (vs,t) ← IteratorRegrow.Read.views (← take [.rp,.semi] t)
  if fill.isSome then return (⟨.fill,n,vs⟩,t)
  return (⟨.reverse,n,vs⟩,← take writer t)

end Read
end JsProof.Test262.IteratorResizeEdit
