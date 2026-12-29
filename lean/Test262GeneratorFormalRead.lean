import Test262GeneratorFormalRun
import Test262KeyedScan

/-!
The generator declaration is Script code. Its parameter and body
both disable the Await grammar parameter. No line break is admitted
between yield and its operand, including inside a block comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorFormal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (Reader take word datum text label)

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def finish (t : Tokens) := do take [.semi] (← label t)

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ 999999); return (n,t)
  | _ => none

def operand (x : String) (t : Tokens) : Option Tokens := do
  let ⟨.word name,_,false⟩::t ← take [.word "yield"] t | none
  guard (x == name)
  return t

def after (field : String) := take [.dot,.word "next",.lp,.rp,.dot,.word field,.comma]

def declaration (t : Tokens) : Option Program := do
  let t ← take [.word "foo",.lp,.word "await",.rp,.lc] t
  let t ← take [.semi,.rc,.semi] (← operand "await" t)
  let (n,t) ← nat (← take [.word "foo",.lp] (← same t))
  let (v,t) ← nat (← after "value" (← take [.rp] t))
  let [] ← finish t | none
  return ⟨.declaration,n,none,none,v,none⟩

def expression (t : Tokens) : Option Program := do
  let boxed := take [.word "a",.eq,.lb] t
  let t ← if let some u := boxed then some u else take [.word "f",.eq] t
  let t ← take [.word "function",.word "*",.lp,.word "a",.rp,.lc] t
  let (k,t) ← nat (← take [.plus] (← operand "a" t))
  let t ← take [.semi,.word "return",.semi,.rc] t
  let t ← if boxed.isSome then
    take [.rb,.semi,.word "var",.word "f",.eq,.word "a",.lb,.decimal 0,.rb,.semi] t
    else take [.semi] t
  let (name,t) ← text (← take [.word "f",.dot,.word "name",.comma] (← same t))
  let (x,t) ← nat (← take [.word "var",.word "g",.eq,.word "f",.lp] (← finish t))
  let t ← take [.rp,.semi] t
  let (y,t) ← nat (← after "value" (← take [.word "g"] (← same t)))
  let t ← after "done" (← take [.word "g"] (← same (← finish t)))
  let (.flag done,t) ← datum t | none
  let [] ← finish t | none
  return ⟨if boxed.isSome then .element else .initializer,x,some k,some name,y,some done⟩
end Read

def parse (t : Tokens) : Option Program := do
  if let some u := KeyedTable.Read.take [.word "function",.word "*"] t then Read.declaration u
  else Read.expression (← KeyedTable.Read.take [.word "var"] t)
end JsProof.Test262.GeneratorFormal
