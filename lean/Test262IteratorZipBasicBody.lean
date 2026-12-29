import Test262IteratorZipBasicSetup
import Test262IteratorZipScript

/-!
Read both the keyed and positional scripts. The syntax of the
post-prefix loop determines the asserted mode, independently of
the options objects supplied at each call. Labels may vary but
must remain effect-free string expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := IteratorZip.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '=','='::'='::rest => some (.word "===",3,rest)
  | '?',rest => some (.word "?",1,rest)
  | _,_ => IteratorZip.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported joint iterator token"
  else reject "syntax" "unsupported Unicode line separator"



open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
namespace Read
open IteratorZip.Read (compare endObj decl body nonLine natural staticMethod)
open KeyedTable.Read (Reader take word Atom text)
open IteratorStream.Read (list commaList)
def suffix (name : String) (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.word name,.plus] t)
  take [.rp,.semi] t

def endResult (t : Tokens) : Option Tokens := do
  let t ← take [.word "assertIteratorResult",.lp,.word "it",.dot,.word "next",.lp,.rp,.comma,
    .word "undefined",.comma,.word "true",.comma] t
  suffix "label" t

def strict (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "minLength",.word "===",.word "maxLength",.rp,.lc] t
  let t ← take [.rc,.word "else",.lc,.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.word "function",.lp,.rp,.lc,.word "it",.dot,.word "next",
    .lp,.rp,.semi,.rc,.comma,.word "label",.plus] (← endResult t)
  let (_,t) ← text t
  let (_,t) ← text (← take [.plus,.word "minLength",.plus] t)
  take [.rp,.semi,.rc] t

def extraHeader (keyed : Bool) (t : Tokens) : Option Tokens := do
  let t ← if keyed then take [.word "var",.word "expectedKeys",.eq,.word "Object",.dot,
    .word "keys",.lp,.word "inputs",.rp,.semi] t else some t
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.word "minLength",.semi,
    .word "i",.word "<",.word "maxLength",.semi,.word "i"] t
  let t ← take [.rp,.lc,.word "var",.word "itemLabel",.eq,.word "label",.plus]
    (← KeyedScan.postfixInc t)
  let (_,t) ← text t
  take [.plus,.word "i",.semi,.word "var",.word "result",.eq,.word "it",.dot,
    .word "next",.lp,.rp,.semi,.word "var",.word "value",.eq,.word "result",.dot,.word "value",
    .semi,.word "assertIteratorResult",.lp,.word "result",.comma,.word "value",.comma,
    .word "false",.comma,.word "itemLabel",.rp,.semi] t

def checkKeys (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "keys",.lp,.word "value",.rp,.comma,.word "expectedKeys",
    .comma] (← compare t)
  suffix "itemLabel" t

def extraBody (keyed : Bool) (t : Tokens) : Option Tokens := do
  let t ← if keyed then
    take [.word "Object",.dot,.word "values",.lp,.word "inputs",.rp]
      (← decl "expectedValues" (← checkKeys t))
    else take [.word "inputs"] (← decl "expected" t)
  let t ← take [.dot,.word "map",.lp,.word "function",.lp,.word "input",.comma,.word "j",.rp,
    .lc,.word "return"] t
  let t ← take [.word "i",.word "<",.word "input",.dot,.word "length",.word "?",.word "input",
    .lb,.word "i",.rb,.colon,.word "getPaddingForInput",.lp,.word "j",.rp,.semi,.rc,.rp,
    .semi] (← nonLine t)
  let t ← compare t
  let t ← if keyed then take [.word "Object",.dot,.word "values",.lp,.word "value",.rp,.comma,
    .word "expectedValues",.comma] t else take [.word "value",.comma,.word "expected",.comma] t
  endResult (← take [.rc] (← suffix "itemLabel" t))

def assertions (more keyed : Bool) : Reader Mode := fun t => do
  let t ← take [.word (if keyed then "assertZippedKeyed" else "assertZipped"),.lp,.word "it",
    .comma,.word "inputs",.comma,.word "minLength",.comma,.word "label",.rp,.semi] t
  if more then return (.longest,← extraBody keyed (← extraHeader keyed t))
  if let some t := endResult t then return (.shortest,t)
  return (.strict,← strict t)

def header : Reader (Bool × Mode) := fun t => do
  let t ← take [.word "function",.word "testSequence",.lp,.word "inputs",.comma,.word "inputsLabel",
    .comma,.word "minLength",.comma,.word "maxLength",.rp,.lc,.word "function",.word "test",
    .lp,.word "options",.comma,.word "optionsLabel"] t
  let extra := take [.comma,.word "getPaddingForInput"] t
  let t ← take [.rp,.lc,.word "var",.word "label",.eq,.word "optionsLabel",.plus] (extra.getD t)
  let (_,t) ← text t
  let t ← take [.plus,.word "inputsLabel",.semi] t
  let (keyed,t) ← staticMethod (← decl "it" t)
  let t ← take [.word "inputs",.comma,.word "options",.rp,.semi] t
  let (mode,t) ← assertions extra.isSome keyed t
  return ((keyed,mode),← take [.rc] t)
end Read
end JsProof.Test262.IteratorZipBasic
