import Test262GeneratorCaptureTrace
import Test262KeyedScan

/-!
A single function call with no arguments. The arguments form is
admitted only in sloppy mode by valid. The other forms require a
single named function identity shared by every getter and setter.
The two spelling choices avoid capturing helpers or the global args.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (Reader take word text label)
open Names (Action Origin Expect)

def star : Reader Bool := fun t =>
  match take [.word "*"] t with
  | some u => some (true,u)
  | none => some (false,t)

def short : Reader String := fun t => do
  let (s,t) ← word t
  guard (s == "g" || s == "f")
  return (s,t)

def call (name : String) (gen : Bool) (t : Tokens) := do
  let t ← take [.word name,.lp,.rp] t
  if gen then take [.dot,.word "next",.lp,.rp,.semi] t else take [.semi] t

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def finish (t : Tokens) := do take [.semi] (← label t)

def functionHead : Reader (Bool × Bool × String) := fun t => do
  if let some t := take [.word "function"] t then
    let (g,t) ← star t
    let (x,t) ← short t
    return ((true,g,x),t)
  let (x,t) ← short (← take [.word "var"] t)
  let (g,t) ← star (← take [.eq,.word "function"] t)
  return ((false,g,x),t)

def arguments (t : Tokens) : Option ArgumentsCase := do
  let ((decl,g,x),t) ← functionHead t
  let t ← take [.lp,.word "x",.eq,.word "args",.eq,.word "arguments",.rp,.lc] t
  let (k,t) ← if let some t := take [.word "let",.word "arguments",.semi] t then
    some (Shadow.lexical,t)
  else do
    let t ← take [.word "function",.word "arguments",.lp,.rp,.lc,.rc] t
    pure (Shadow.hoisted,t)
  let t ← if decl then take [.rc] t else take [.rc,.semi] t
  let t ← same (← call x g t)
  let (s,t) ← text (← take [.word "typeof",.word "args",.comma] t)
  let t ← same (← finish t)
  let ⟨.decimal n,_,_⟩::t ← take [.word "args",.dot,.word "length",.comma] t | none
  guard (n ≤ 32)
  let [] ← finish t | none
  return ⟨g,decl,k,s,n⟩

def closure (name source : String) (setter : Bool) (t : Tokens) := do
  let t ← take [.word name,.eq,.word "function",.lp,.rp,.lc] t
  if setter then take [.word source,.eq,.word "null",.semi,.rc] t
  else take [.word "return",.word source,.semi,.rc] t

def namedFunction : Reader (Bool × String) := fun t => do
  let (g,t) ← star (← take [.word "var",.word "func",.eq,.word "function"] t)
  let (x,t) ← short t
  return ((g,x),← take [.lp] t)

def outside : Reader (String × Text) := fun t => do
  let (x,t) ← short (← take [.word "var"] t)
  let (v,t) ← text (← take [.eq] t)
  return ((x,v),← take [.semi] t)

def expected : Reader Expect := fun t => do
  let t ← take [.comma] t
  if let some t := take [.word "func"] t then return (.self,← finish t)
  if let some t := take [.word "null"] t then return (.literal .null,← finish t)
  let (v,t) ← text t
  return (.literal (.text v),← finish t)

def closed (t : Tokens) : Option Names.Plan := do
  let ((g,x),t) ← namedFunction t
  let t ← closure "probe" x false (← take [.rp,.lc] t)
  let ((y,initial),t) ← outside (← take [.semi,.rc,.semi] t)
  guard (x == y)
  let (a,t) ← expected (← take [.word x] (← same (← call "func" g t)))
  let (b,[]) ← expected (← take [.word "probe",.lp,.rp] (← same t)) | none
  return ⟨g,false,x,initial,[.check .before a,.check .body b]⟩
end Read
end JsProof.Test262.GeneratorCapture
