import Test262IteratorZipSyntax
import Test262IteratorStreamOperands

/-!
Whole-script lexer for iterator literals. Extend the restricted
scanner by one atomic += token. Preserve the line-break restrictions
on throw, return, and postfix increment. Log strings and booleans are
operands of the program, independent of the expected log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '+','='::rest => some (.word "+=",2,rest)
  | _,_ => IteratorStream.punctuation line c cs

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
open KeyedTable.Read (Reader take datum label word Atom)
open IteratorStream.Read (list commaList)
open Iteration.Helper (Request)
abbrev string := KeyedTable.Read.text

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def compare := take [.word "assert",.dot,.word "compareArray",.lp]
def endCheck (t : Tokens) := do take [.semi] (← label t)
def endObj (t : Tokens) := take [.rc] ((take [.comma] t).getD t)
def func := take [.word "function",.lp,.rp,.lc]
def decl (name : String) := take [.word "var",.word name,.eq]
def initLog (t : Tokens) := do take [.lb,.rb,.semi] (← decl "log" t)
def thrown := take [.word "assert",.dot,.word "throws",.lp]
def body (name : String) := take [.word name,.lp,.rp,.lc]
def push := take [.word "log",.dot,.word "push",.lp]
def closePush := take [.rp,.semi]
def nonLine (t : Tokens) : Option Tokens :=
  match t with | ⟨_,_,false⟩::_ => some t | _ => none

def natural : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n < 65536 then some (n,t) else none
  | _ => none

def bool : Reader Bool := fun t => do
  if let some u := take [.word "true"] t then return (true,u)
  return (false,← take [.word "false"] t)

def failure (custom : Bool) : Reader Failure := fun t => do
  let (msg,u) ← word t
  match msg with
  | "TypeError" => return (.typeError,u)
  | "Test262Error" => return (.test,u)
  | "ExpectedError" => guard custom; return (.expected,u)
  | _ => none

def raises (custom : Bool) : Reader Reply := fun t => do
  let t ← nonLine (← take [.word "throw"] t)
  let (err,t) ← failure custom (← take [.word "new"] t)
  let t ← take [.lp] t
  let t := if let ⟨.text _,_,_⟩::u := t then u else t
  return (.raises err,← take [.rp,.semi] t)

def returned : Reader Reply := fun t => do
  let t ← take [.lc] (← nonLine (← take [.word "return"] t))
  if let some t := take [.rc,.semi] t then return (.plain,t)
  let (v,t) ← if let some u := take [.word "value",.colon] t then do
    let (n,u) ← natural u
    some (num n,← take [.comma] u)
    else some (Objects.Value.undef,t)
  let (done,t) ← bool (← take [.word "done",.colon] t)
  return (.result done v,← take [.semi] (← endObj t))

def checkThis (self : String) (t : Tokens) := do
  let t ← endCheck (← take [.word "this",.comma,.word self] (← same t))
  endCheck (← take [.word "arguments",.dot,.word "length",.comma,.decimal 0] (← same t))

def logged (custom : Bool) (self name : String) : Reader Method := fun t => do
  let t ← body name t
  let t := (checkThis self t).getD t
  let (msg,t) ← string (← push t)
  let t ← closePush t
  let (reply,t) ← if let some r := raises custom t then some r
    else if let some r := returned t then some r else some (Reply.empty,t)
  return (⟨some msg,reply⟩,← take [.rc] t)

def sourceName : Reader String := fun t => do
  let (self,t) ← word t
  guard (["first","second","third","fourth","empty","underlying"].contains self)
  return (self,t)

def regular (custom : Bool) : Reader (String × Source) := fun t => do
  let (self,t) ← sourceName (← take [.word "var"] t)
  let (advance,t) ← logged custom self "next" (← take [.eq,.lc] t)
  let (finish,t) ← logged custom self "return" (← take [.comma] t)
  return ((self,.literal advance finish),← take [.semi] (← endObj t))

def request : Reader Request := fun t => do
  let (name,t) ← word (← take [.word "it",.dot] t)
  let t ← take [.lp,.rp,.semi] t
  match name with
  | "next" => return (.next,t)
  | "return" => return (.leave,t)
  | _ => none

def assertLog : Reader Action := fun t => do
  let (xs,t) ← list string (← take [.word "log",.comma] (← compare t))
  return (.trace xs,← endCheck t)

def caught (custom : Bool) : Reader (Request × Failure) := fun t => do
  let (err,t) ← failure custom (← thrown t)
  let (q,t) ← request (← func (← take [.comma] t))
  return ((q,err),← endCheck (← take [.rc] t))

def isDone (checkUndefined done : Bool) (t : Tokens) : Option Tokens := do
  let t ← if checkUndefined then do
    endCheck (← take [.word "result",.dot,.word "value",.comma,.word "undefined"] (← same t))
    else some t
  let t ← take [.word "result",.dot,.word "done",.comma] (← same t)
  endCheck (← take [.word (if done then "true" else "false")] t)
end Read
end JsProof.Test262.IteratorZip
