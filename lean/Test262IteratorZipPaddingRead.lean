import Test262IteratorZipPaddingRun
import Test262IteratorZipProxyScript

/-!
The loop bounds, padding source, proxy callbacks and expected
trace construction are read separately. The <= operator is one
lexical token, so < followed by a spaced = is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipPadding
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipProxy (Memory initial dense literal proxy custom expect Opened opened)

abbrev Tokens := IteratorZip.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '<','='::rest => some (.word "<=",2,rest)
  | _,_ => IteratorZip.Templates.atom line c cs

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



namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod checkThis)
open KeyedTable.Read (Reader take label word text Atom datum)
open IteratorStream.Read (list commaList)
open IteratorZipGate.Read (caught loop)
open IteratorZipProxy.Read (event answer returnsSelf next elementIterator factory
  proxyHead allow getEnd finish args)

def beginFor (s : String) :=
  take [.word "for",.lp,.word "var",.word s,.eq,.decimal 0,.semi,.word s]

def bound (s : String) : Reader Nat := fun t => do
  let t ← take [.word "<="] (← beginFor s t)
  let t ← if s = "k" then take [.word "n",.plus] t else some t
  let (n,t) ← natural t
  guard (n ≤ 8)
  return (n,← take [.semi,.word "++",.word s,.rp,.lc] t)

def mode := take [.lc,.word "mode",.colon,.str (ascii "longest"),.comma,.word "padding"]

def zip (keyed : Bool) (t : Tokens) := do
  let (name,t) ← staticMethod t
  guard (name = keyed)
  let t ← mode (← take [.word "iterables",.comma] t)
  take [.rp,.semi] (← endObj t)

def check (s : String) (t : Tokens) := do
  let t ← endCheck (← take [.word "log",.comma,.word s] (← compare t))
  let [] ← take [.rc,.rc] t | none
  pure ()

def values (s name : String) (t : Tokens) := do
  take [.word "Array",.lp,.word name,.rp,.dot,.word "fill",.lp] (← decl s t)

def asserted (t : Tokens) := do
  let (false,t) ← staticMethod (← IteratorZipGate.Read.throwing t) | none
  let t ← mode (← take [.lb,.rb,.comma] t)
  let t ← endObj (← take [.colon,.lc,.rc] t)
  endCheck (← take [.rp,.semi,.rc] t)

def source : Reader (Text × Text × Text × Text) := fun t => do
  let (name,t) ← IteratorZipProxy.Read.call true (← decl "padding" t)
  let t ← IteratorZipProxy.Read.symbolMethod (← take [.lc] t)
  let (start,t) ← event t
  let (advance,t) ← next "padding" (← returnsSelf "padding" t)
  let (close,t) ← event (← body "return" t)
  let t ← take [.lc,.rc,.semi,.rc] (← answer (← checkThis "padding" t))
  return ((name,start,advance,close),← take [.rp,.semi] (← endObj t))

def append := take [.word "expected",.dot,.word "push",.lp]

def once : Reader Text := fun t => do
  let (s,t) ← text (← append t)
  return (s,← take [.rp,.semi,.rc] t)

def expansion : Reader (List Text × Text × Text × List Text) := fun t => do
  let (first,t) ← list text (← decl "expected" t)
  let t ← beginFor "i" (← take [.semi] t)
  let t ← take [.word "<",.word "Math",.dot,.word "min",.lp,.word "n",.comma,.word "k",.rp,
    .semi,.word "++",.word "i",.rp,.lc] t
  let (times,t) ← once t
  let (short,t) ← once (← take [.word "if",.lp,.word "n",.word ">",.word "k",.rp,.lc] t)
  let (full,t) ← commaList text .rp 10 (← append (← take [.word "else",.lc] t))
  return ((first,times,short,full),← take [.semi,.rc] t)

def arrays (t : Tokens) : Option Program := do
  let (last,t) ← bound "n" (← asserted (← factory false true t))
  let t ← take [.lb,.rb,.rp,.semi] (← values "iterables" "n" t)
  let (extra,t) ← bound "k" t
  let t ← take [.decimal 0,.rp,.semi] (← values "elements" "k" t)
  let ((name,start,advance,close),t) ← source (← initLog (← elementIterator t))
  let ((first,times,short,full),t) ← expansion (← zip false t)
  check "expected" t
  return ⟨last,extra,.array ⟨name,start,advance,close,first,times,short,full⟩⟩

end Read
end JsProof.Test262.IteratorZipPadding
