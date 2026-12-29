import Test262TypedImmutableGateSyntax
import Test262IteratorStableSyntax
import Test262TypedImmutableDefineAt
import Test262RegExpScan

/-!
Only the replacer accepts a regular-expression literal. The scanner
keeps the slash delimiters and all flags. Require the exact pattern
and replacement, and reject a line break after return, in a regexp,
or before a postfix increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding same raises)
open TypedImmutableGate.Read (construct onlyImmutable)
abbrev Tokens := Lex.Tokens

def part (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '/' then RegExpScan.token [] cs else IteratorStable.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,tail) := ArrayLines.comment (pos+2) cs
    scan next line rev n tail
  | n+1, '/' :: '*' :: cs => do
    let (stride,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+stride) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (c.toNat < 128)
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,stride,tail) ← part line c cs
    scan (pos+stride) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  match scan 0 false [] s.utf8ByteSize cs with
  | some ts => if KeyedScan.safeLines cs then .ok ts else reject "syntax" "line separator"
  | none => reject "syntax" "unsupported descriptor token"

structure Program where
  source : Column
  alternate : Text
  deriving Repr, Lean.ToExpr

inductive Piece where
  | repr
  | start (source : Column)
  | copy
  | validate (bad : Bool)
  | values (alternate : Text)
  | guards
  | changes
  | close
  deriving Repr, Lean.ToExpr

def pattern := "/\"([0-9]+n|-0)\"/"

namespace Read

def strictEqual : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def repr : Reader Piece := fun t => do
  let t ← take [.word "function",.word "reprDesc",.lp,.word "desc",.rp,.lc] t
  let t ← take [.word "JSON",.dot,.word "stringify",.lp,.word "desc",.comma]
    (← take (binding "str") t)
  let t ← take [.word "function",.lp,.word "_key",.comma,.word "value",.rp,.lc] t
  let t ← strictEqual (← take [.word "if",.lp,.word "typeof",.word "value"] t)
  let t ← take [.str (ascii "bigint"),.rp,.word "return",.word "String",.lp,.word "value",
    .rp,.plus,.str [110],.semi] t
  let t ← take [.word "if",.lp,.word "isNegativeZero",.lp,.word "value",.rp,.rp,
    .word "return",.str [45,48],.semi] t
  let t ← take [.word "return",.word "value",.semi,.rc,.rp,.semi] t
  let t ← take [.word "return",.word "str",.dot,.word "replace",.lp] t
  return (.repr,← take [.word pattern,.comma,.str [36,49],.rp,.semi,.rc] t)

def descriptor := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
  .word "sample",.comma,.str [48],.rp]

def start : Reader Piece := fun t => do
  let t ← take [.word "testWithAllTypedArrayConstructors",.lp,.word "function",
    .lp,.word "TA",.comma,.word "makeCtorArg",.rp,.lc] t
  let (source,t) ← construct (← take (binding "sample") t)
  return (.start source,← take [.semi] (← descriptor (← take (binding "descriptor") t)))

def loop (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word name,.eq,.decimal 0,.semi,.word name] t
  let t ← if name = "vx" then take [.word "<=",.word "badValues",.dot,.word "length"] t
    else take [.word "<",.decimal 2] t
  let ⟨.word "++",_,false⟩::t ← take [.semi,.word name] t | none
  take [.rp,.lc] t

def loops (ext : String) (t : Tokens) : Option Tokens := do
  let t ← loop ("c" ++ ext) (← loop ("v" ++ ext) t)
  loop ("w" ++ ext) (← loop ("e" ++ ext) t)

def assign (obj mark field : String) := take [.word "if",.lp,.word mark,.rp,
  .word obj,.dot,.word field,.eq]

def reuse (obj mark field : String) (t : Tokens) : Option Tokens := do
  take [.word "descriptor",.dot,.word field,.semi] (← assign obj mark field t)

def copied (obj : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.rc,.semi] (← take (binding obj) t)
  let t ← reuse obj "c" "configurable" (← reuse obj "v" "value" t)
  reuse obj "w" "writable" (← reuse obj "e" "enumerable" t)

end Read
end JsProof.Test262.TypedImmutableDefine
