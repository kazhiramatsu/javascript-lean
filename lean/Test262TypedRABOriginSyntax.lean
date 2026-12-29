import Test262IteratorResizeEditSyntax

/-!
The two nested loops select a source and destination constructor.
A source index and byte offset always use the source kind's width.
The target width is parsed separately in clients.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

def punctuation (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '!','='::'='::_ | '?','?'::_ | '?','.'::_ => none
  | '!','='::rest => some (.word "!=",2,rest)
  | '?',_ => some (.word "?",1,cs)
  | _,_ => IteratorResizeEdit.punctuation line c cs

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
    | none => reject "syntax" "unsupported typed-array source token"
  else reject "syntax" "unsupported Unicode line separator"




inductive Edit where
  | resize (n : Nat)
  | write (n : Nat)
  deriving Lean.ToExpr, Repr

namespace Read

def classifier : Parts :=
  [.word "function",.word "IsBigIntTypedArray",.lp,.word "ta",.rp,.lc,.word "return",
    .word "ta",.word "instanceof",.word "BigInt64Array",.word "||",.word "ta",
    .word "instanceof",.word "BigUint64Array",.semi,.rc]

def pair : Parts :=
  [.word "for",.lp,.word "let",.word "targetCtor",.word "of",.word "ctors",.rp,.lc,
   .word "for",.lp,.word "let",.word "sourceCtor",.word "of",.word "ctors",.rp,.lc]

def width : Reader Nat := fun t => do
  let (n,t) ← nat t
  if let some t := take [.word "*",.word "sourceCtor",.dot,.word "BYTES_PER_ELEMENT"] t then
    return (n,t)
  guard (n = 0)
  return (0,t)

def site (x : Name) : Reader Region := fun t => do
  let (y,t) ← name (← take [.word "const"] t)
  guard (x = y)
  let (offset,t) ← width (← take [.eq,.word "new",.word "sourceCtor",.lp,.word "rab",.comma] t)
  if let some t := take [.comma] t then
    let (n,t) ← nat t
    return (⟨offset,some n⟩,← take [.rp,.semi] t)
  return (⟨offset,none⟩,← take [.rp,.semi] t)

def source : Reader Setup := fun t => do
  let (n,t) ← width (← take [.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t)
  let (limit,t) ← width (← take [.comma] t)
  guard (limit = 8)
  let (a,t) ← site .fixed (← take [.rp,.semi] t)
  let (b,t) ← site .offset t
  let (c,t) ← site .tracking t
  let (d,t) ← site .trackingOffset t
  let t ← take [.word "const",.word "taFull",.eq,.word "new",.word "sourceCtor",.lp,
    .word "rab",.rp,.semi] t
  return (⟨n,a,b,c,d⟩,t)

def edit : Reader Edit := fun t => do
  if let some t := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,t) ← width t
    return (.resize n,← take [.rp,.semi] t)
  let (n,t) ← nat (← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,
    .semi,.word "i",.word "<"] t)
  let t ← take [.semi,.word "++",.word "i",.rp,.lc,.word "taFull",.lb,.word "i",.rb,
    .eq,.word "MayNeedBigInt",.lp,.word "taFull",.comma,.word "i",.plus,.decimal 1,
    .rp,.semi,.rc] t
  return (.write n,t)

def raise (why : String) (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩ :: t ← take [.word "assert",.dot,.word "throws",.lp,
    .word why,.comma,.lp,.rp] t | none
  take [.lc] t

end Read
end JsProof.Test262.TypedRABOrigin
