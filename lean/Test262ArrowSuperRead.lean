import Test262ArrowSuperRun

/-!
The grammar distinguishes explicit and default constructors and consumes
the complete error callback. The exception class must be ReferenceError.
SameValue targets the outer count variable and runs after the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

abbrev lex := AsyncFromSync.lexAll
namespace Read
open ArrowCapture.Read (under increment)
open ArrowBindings.Read (assertion)

def method (name : String) (t : Tokens) :=
  take [.word name,.lp,.rp,.lc] t

def bump (name : String) (t : Tokens) := do
  take [.rc] (← increment "count" (← method name t))

def start (f : Form) (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "count",.eq,.number 0,.semi,.word "class",.word "A",.lc] t
  let t ← if f.childMethod then some t else bump "constructor" t
  let t ← if f.baseMethod then bump "increment" t else some t
  let t ← take [.rc,.word "class",.word "B",.word "extends",.word "A",.lc] t
  method (if f.childMethod then "incrementer" else "constructor") t

def construct (t : Tokens) := take [.word "super",.lp,.rp] t

def inner (call : Bool) (t : Tokens) : Option Tokens := do
  let t ← under (← take [.lp] t)
  let t ← if call then construct t else take [.word "super",.dot,.word "increment",.lp,.rp] t
  take [.rp,.lp,.rp,.semi] t

def body (t : Tokens) : Form → Option Tokens
  | .rebinding => do
    let t ← take [.semi,.word "this",.dot,.word "af",.eq] (← construct t)
    take [.semi] (← construct (← under t))
  | .inConstructor => do inner false (← take [.semi] (← construct t))
  | .inMethod => inner false t
  | .lexical => inner true t

def create (x : String) (t : Tokens) :=
  take [.rc,.rc,.word "var",.word x,.eq,.word "new",.word "B",.lp,.rp,.semi] t

def observe (t : Tokens) : Form → Option Tokens
  | .rebinding => do
    let t ← create "b" t
    take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
      .word "function",.lp,.rp,.lc,.word "b",.dot,.word "af",.lp,.rp,.semi,
      .rc,.rp,.semi] t
  | .inMethod => do
    take [.word "bar",.dot,.word "incrementer",.lp,.rp,.semi] (← create "bar" t)
  | _ => create "bar" t

def count (f : Form) (t : Tokens) : Option (Program × Tokens) := do
  let (n,t) ← numberToken (← take [.word "count",.comma] (← assertion t))
  match f with
  | .rebinding =>
    let (msg,t) ← textToken (← take [.comma] t)
    pure (⟨.rebinding,n,some msg⟩,← take [.rp,.semi] t)
  | _ => pure (⟨f,n,none⟩,← take [.rp,.semi] t)

def program (f : Form) : Reader Program := fun ts => do
  let t ← body (← start f ts) f
  count f (← observe t f)

def script (t : Tokens) := program .rebinding t <|> program .inConstructor t <|>
  program .inMethod t <|> program .lexical t
end Read

end JsProof.Test262.ArrowSuper
