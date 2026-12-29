import Test262TypedChangeInvalidSyntax
import Test262IteratorSearchConversion

/-!
Recover the two nested constructor loops, timing of the resize,
species override and both lengths. Templates are restricted to three
side-effect-free combinations of the iteration variable and constructor
names. A literal backtick outside this grammar is not a supported token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open IteratorResize.Read (nat)
abbrev Tokens := Lex.Tokens

def simple := "`${TA.name} with startIndex = ${startIndex}`"
def kind := "`is an instance of ${TargetTA.name}`"
def pair := "`${SourceTA.name} to ${TargetTA.name} with startIndex = ${startIndex}`"

open TypedChangeInvalid (template)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '`',_ => template simple (c::cs) <|> template kind (c::cs) <|> template pair (c::cs)
  | '<','='::rest => some (.word "<=",2,rest)
  | _,_ => KeyedScan.atom line c cs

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
    let (k,stride,tail) ← atom line c cs
    scan (pos+stride) false (⟨k,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported slice token"
  else reject "syntax" "unsupported Unicode line separator"

structure Iteration where
  fill : Nat
  shrink : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  n : Nat
  first : Iteration
  cross : Iteration
  deriving Repr, Lean.ToExpr

inductive Piece where
  | size (n : Nat)
  | setup (override : Bool)
  | loop (it : Iteration)
  | check (override : Bool)
  deriving Repr, Lean.ToExpr

namespace Read

def size : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "var",.word "N",.eq] t)
  return (n,← take [.semi] t)

def roster (name : String) := take [.word "for",.lp,.word "var",.word name,.word "of",
  .word "typedArrayConstructors",.rp,.lc]

def setup (own : Bool) (t : Tokens) : Option Tokens := do
  let name := if own then "SourceTA" else "TA"
  let t ← roster name t
  let t ← if own then roster "TargetTA" t else some t
  let t ← take [.word "var",.word "byteLength",.eq,.word "N",.word "*",
    .word name,.dot,.word "BYTES_PER_ELEMENT",.semi] t
  let t ← take [.word "var",.word "buffer",.eq,.word "new",.word "ArrayBuffer",.lp,
    .word "byteLength",.comma,.lc,.word "maxByteLength",.colon,.word "byteLength",.rc,.rp,.semi] t
  let t ← take [.word "var",.word "ta",.eq,.word "new",.word name,.lp,.word "buffer",.rp,.semi] t
  if !own then return t
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ta",.comma,
    .str (Assignments.ascii "constructor"),.comma,.lc] t
  take [.word "value",.colon,.word "TargetTA",.comma,.rc,.rp,.semi] t

def loop : Reader Iteration := fun t => do
  let t ← take [.word "for",.lp,.word "var",.word "startIndex",.eq,.decimal 0,.semi,
    .word "startIndex",.word "<=",.word "N",.semi,.word "++",.word "startIndex",.rp,.lc] t
  let t ← take [.word "buffer",.dot,.word "resize",.lp,.word "byteLength",.rp,.semi] t
  let (x,t) ← nat (← take [.word "ta",.dot,.word "fill",.lp] t)
  let t ← take [.rp,.semi,.word "var",.word "start",.eq,.lc,.word "valueOf",.lp,.rp,.lc] t
  let (z,t) ← nat (← take [.word "ta",.dot,.word "buffer",.dot,.word "resize",.lp] t)
  let ⟨.word "startIndex",_,false⟩::t ← take [.rp,.semi,.word "return"] t | none
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "sliced",.eq,.word "ta",
    .dot,.word "slice",.lp,.word "start",.rp,.semi] t
  return (⟨x,z⟩,t)

def test (own : Bool) (t : Tokens) : Option Tokens := do
  let name := if own then "TargetTA" else "TA"
  let t ← if own then take [.word "assert",.lp,.word "sliced",.word "instanceof",
    .word name,.comma,.word kind,.rp,.semi] t else some t
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "sliced",.comma,
    .word "new",.word name,.lp,.word "N",.minus,.word "startIndex",.rp] t
  let t ← take [.comma,.word (if own then pair else simple),.rp,.semi,.rc,.rc] t
  if own then take [.rc] t else some t

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  if let some (n,[]) := Read.size ts then return .size n
  if let some [] := Read.setup false ts then return .setup false
  if let some [] := Read.setup true ts then return .setup true
  if let some (i,[]) := Read.loop ts then return .loop i
  if let some [] := Read.test false ts then return .check false
  if let some [] := Read.test true ts then return .check true
  none

def grouped : List Piece → Option Program
  | [.size n,.setup false,.loop x,.check false,.setup true,.loop y,.check true] =>
    some ⟨n,x,y⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (n,ts) ← Read.size ts
  let (a,ts) ← Read.loop (← Read.setup false ts)
  let (b,ts) ← Read.loop (← Read.setup true (← Read.test false ts))
  let [] ← Read.test true ts | none
  return ⟨n,a,b⟩
end JsProof.Test262.TypedRABZero
