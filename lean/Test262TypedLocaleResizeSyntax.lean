import Test262IteratorStableSyntax

/-!
The locale helper concatenates its result with +=. Require the two
punctuator bytes to be adjacent. Delegate every other non-comment
token to the existing resizable view scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)

abbrev Tokens := Lex.Tokens
abbrev Cell := Option Nat
abbrev Expected := List Cell

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, '+' :: '=' :: cs =>
    scan (pos+2) false (⟨.word "+=",pos,line⟩::rev) n cs
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← IteratorStable.punctuation line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported locale value"
  else reject "syntax" "unsupported Unicode line separator"

inductive Command where
  | mutate (m : Mutation)
  | invoke (x : Name) (expected : Option Expected)
  deriving Repr, Lean.ToExpr

structure Hook where
  target : Nat
  result : Expected
  deriving Repr, Lean.ToExpr

inductive Script where
  | ordinary (setup : Setup) (actions : List Command)
  | overridden (fixed tracking : Hook)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | setup (s : Setup)
  | helper
  | step (a : Command)
  | save
  | beginLoop (fixed : Bool)
  | install (big : Bool) (size : Nat)
  | close
  | restore
  deriving Repr, Lean.ToExpr
end JsProof.Test262.TypedLocaleResize
