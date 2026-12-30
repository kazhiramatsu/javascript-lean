import Test262IntlRelativeCtor
import Test262IntlRelativeInput

/-!
Keep the typeof probe separate from the invoked method. Some
formatToParts programs first probe the type of format. Neither name is
inferred from the location of the source file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (take message)
open IntlConstruction.Read (assertion ascii)
open JsProof.Test262.Runtime (Lexeme)

namespace Parse

def method : Reader Method
  | ⟨.word "format",_⟩::t => some (.format,t)
  | ⟨.word "formatToParts",_⟩::t => some (.parts,t)
  | _ => none

def setup (ts : Tokens) : Option (Method × Tokens) := do
  let t ← take [.word "const",.word "rtf",.eq,.word "new",.word "Intl",.dot,
    .word "RelativeTimeFormat",.lp,.str tag,.rp,.semi] ts
  let (checked,t) ← method (← take (assertion ++ [.word "typeof",.word "rtf",.dot]) t)
  return (checked,← message (← take [.comma,.str (ascii "function")] t))

def invoke (ts : Tokens) : Option (Method × Tokens) := do
  let (m,t) ← method (← take [.word "rtf",.dot] ts)
  return (m,← take [.lp] t)

def raises (name : String) (ts : Tokens) : Option (Method × Tokens) := do
  let ⟨.arrow,false⟩::rest ← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.lp,.rp] ts | none
  invoke rest

def loop (ids : List Lexeme) (ts : Tokens) :=
  take ([.word "for",.lp,.word "const"] ++ ids ++ [.word "of",.word "values",.rp,.lc]) ts

def second := Lexeme.str (ascii "second")
def values : List Lexeme := [.word "const",.word "values",.eq,.lb]
end Parse
end JsProof.Test262.IntlRelative
