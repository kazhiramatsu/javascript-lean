import Test262SmTypedStableZero
import Test262SmGeneratorSyntaxGoal

/-!
Separate the outer exponent and inner fill bindings. Only the comparator with exact bucket syntax is admitted. Require a contiguous arrow with no intervening LineTerminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedStable
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open AsyncFromSync (numberToken tight)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '*','*'::'='::_ | '<','<'::_ | '|','|'::_ | '|','='::_ | '/','='::_ => none
  | '<','='::rest => some (.symbol (.word "<="),rest)
  | '<',rest => some (.symbol (.word "<"),rest)
  | '*','*'::rest => some (.symbol (.word "#power"),rest)
  | '|',rest => some (.symbol (.word "|"),rest)
  | '/','/'::_ | '/','*'::_ => SmGeneratorSyntax.piece line c cs
  | '/',rest => some (.symbol (.word "/"),rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  start : Nat
  stop : Nat
  expected : List Nat
  deriving Lean.ToExpr

def assertion (i : Nat) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (← take [.word "assert",.dot,.word "sameValue",.lp,.word "ta",.lb,
    .number i,.rb,.comma] ts)
  pure (n,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← numberToken (← take [.word "for",.lp,.word "let",.word "i",.eq] ts)
  let (b,t) ← numberToken (← take [.semi,.word "i",.word "<="] t)
  let t ← take [.semi,.increment,.word "i",.rp,.lc,.word "let",.word "length",.eq,
    .number 2,.word "#power",.word "i",.semi,.word "let",.word "ta",.eq,
    .word "new",.word "Int8Array",.lp,.word "length",.rp,.semi] t
  let t ← take [.word "ta",.lb,.number 0,.rb,.eq,.number 2,.semi,
    .word "ta",.lb,.number 1,.rb,.eq,.number 1,.semi,
    .word "ta",.lb,.number 2,.rb,.eq,.number 0,.semi] t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.number 3,.semi,.word "i",
    .word "<",.word "length",.semi,.increment,.word "i",.rp,.lc,.word "ta",.lb,.word "i",
    .rb,.eq,.number 4,.semi,.rc] t
  let t ← tight (← take [.word "ta",.dot,.word "sort",.lp,.lp,.word "a",.comma,.word "b",.rp] t)
  let t ← take [.arrow,.lp,.word "a",.word "/",.number 4,.word "|",.number 0,.rp,.minus,
    .lp,.word "b",.word "/",.number 4,.word "|",.number 0,.rp,.rp,.semi] t
  let (x,t) ← assertion 0 t
  let (y,t) ← assertion 1 t
  let (z,t) ← assertion 2 t
  let [] ← take [.rc] t | none
  pure ⟨a,b,[x,y,z]⟩

end JsProof.Test262.SmTypedStable
