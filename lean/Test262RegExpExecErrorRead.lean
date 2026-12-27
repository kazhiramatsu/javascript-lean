import Test262RegExpExecErrorRun
import Test262RegExpWordInput
import Test262StringHookInputs

/-! The original literal, input string, replacement and asserted
constructor are parsed independently. No mutation may precede cloning.
Conversion bodies have a closed vocabulary and no free local names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpExecError
abbrev lexAll := RegExpWordScan.lexAll

namespace Parser
open RegExpActions
open TypedArrayBrands (Reader Tokens)
open Objects
open StringScripts.Parser (fields)
open StringHook.Parser (thrower)
open BigIntMethod.Parser (close blockEnd)

def beginIterator : Reader (String × Input)
  | .word "var" :: .word name :: .gt :: .word pat :: .lb :: .word "Symbol" :: .dot ::
      .word "matchAll" :: .rb :: .lp :: .text subject :: .rp :: .semi :: xs => do
    guard (Realm.scriptIdentifier name ∧ (pat = "/./" ∨ pat = "/./g"))
    return ((name,⟨subject,decide (pat = "/./g")⟩),xs)
  | _ => none

def body : Reader Body
  | .word "return" :: .lc :: .word "get" :: .text [48] :: .lp :: .rp :: .lc :: xs => do
    let .rc :: rest ← thrower xs | none
    return (.entry,← blockEnd rest)
  | .word "return" :: .lb :: .lc :: xs => do
    let ([(k,.method ⟨none,.raise⟩)],.rb :: rest) ← fields {} [] 1 xs | none
    guard (k = Conversion.toStringKey)
    return (.conversion,← blockEnd rest)
  | .word "this" :: .dot :: .word "lastIndex" :: .gt :: .lc :: xs => do
    let ([(k,.method ⟨none,.raise⟩)],.semi :: .word "return" :: .lb :: .text text :: .rb :: rest)
      ← fields {} [] 1 xs | none
    guard (k = Conversion.valueOfKey)
    return (.last text,← blockEnd rest)
  | .word "return" :: xs => do
    let (d,rest) ← BoxedMethod.Parser.literal xs
    return (.primitive d,← blockEnd rest)
  | xs => do return (.raise,← thrower xs)

def change : Reader (Change Body)
  | .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "exec" :: .gt ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (b,.semi :: rest) ← body xs | none
    return (.callback b,rest)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "RegExp" ::
      .dot :: .word "prototype" :: .comma :: .text name :: .comma :: .lc ::
      .word "get" :: .lp :: .rp :: .lc :: xs => do
    guard (name = [101,120,101,99])
    let .rc :: .rp :: .semi :: rest ← thrower xs | none
    return (.getter,rest)
  | _ => none

def assertion (name : String) : Tokens → Option Bool
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word obj :: .dot :: .word "next" ::
      .lp :: .rp :: xs => do
    guard (obj = name ∧ (error = "TypeError" ∨ error = "Test262Error"))
    let [] ← close none (← blockEnd xs) | none
    return decide (error = "Test262Error")
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((name,x),tail) ← beginIterator ts
  let (method,rest) ← change tail
  return ⟨x,method,← assertion name rest⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpExecError
