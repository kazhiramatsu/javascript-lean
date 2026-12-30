import Test262StringLocaleEquivalenceSequence
import Test262StringLiteralScan

/-! The full unreachable diagnostic branch is still syntax checked.
The toU helper contains no effectful declaration initializers at global
scope. Its escape and i bindings are local to the function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleEquivalence
open Objects
open Values (Text Number)
open StringScripts (World)
open Strings.Collation (Collator)
open StringCalls (ops)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def rows : Nat → Tokens → Option (Rows × Tokens)
  | n+1,.lb :: .text x :: .comma :: .text y :: .rb :: t => do
    match t with
    | .rb :: .semi :: more | .comma :: .rb :: .semi :: more => return ([(x,y)],more)
    | .comma :: more =>
      let (ps,last) ← rows n more
      return ((x,y) :: ps,last)
    | _ => none
  | _,_ => none

def beginLoop : Tokens → Option Tokens
  | .word "var" :: .word "i" :: .semi :: .word "for" :: .lp :: .word "i" :: .gt ::
      .decimal 0 :: .semi :: .word "i" :: .logical .coalesce :: .word "pairs" :: .dot ::
      .word "length" :: .semi :: .word "i" :: .question :: .rp :: .lc :: t => some t
  | _ => none

def conditional : Tokens → Option (Nat × Tokens)
  | .word "var" :: .word "pair" :: .gt :: .word "pairs" :: .lb :: .word "i" :: .rb ::
      .semi :: .word "if" :: .lp :: .word "pair" :: .lb :: .decimal 0 :: .rb ::
      .dot :: .word "localeCompare" :: .lp :: .word "pair" :: .lb :: .decimal 1 :: .rb ::
      .rp :: .equal true true :: .decimal n :: .rp :: .lc :: t => some (n,t)
  | _ => none

def fail : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
      .sign false :: t => some t
  | _ => none

def report (index : Nat) : Tokens → Option Tokens
  | .word "pair" :: .lb :: .decimal i :: .rb :: .sign false :: .text _ :: .sign false ::
      .word "toU" :: .lp :: .word "pair" :: .lb :: .decimal j :: .rb :: .rp ::
      .sign false :: .text _ :: t => if i = index ∧ j = index then some t else none
  | _ => none

def endLoop : Tokens → Option Tokens
  | .sign false :: t => do
    let .rp :: .semi :: .rc :: .rc :: rest ← report 1 t | none
    return rest
  | _ => none

def helper : Tokens → Option Tokens
  | .word "function" :: .word "toU" :: .lp :: .word "s" :: .rp :: .lc ::
      .word "var" :: .word "result" :: .gt :: .text [] :: .semi ::
      .word "var" :: .word "escape" :: .gt :: .text _ :: .semi ::
      .word "var" :: .word "i" :: .semi :: t => some t
  | _ => none

def body : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "i" :: .gt :: .decimal 0 :: .semi :: .word "i" ::
      .logical .coalesce :: .word "s" :: .dot :: .word "length" :: .semi :: .word "i" ::
      .question :: .rp :: .lc :: .word "var" :: .word "hex" :: .gt :: .word "s" ::
      .dot :: .word "charCodeAt" :: .lp :: .word "i" :: .rp :: .dot :: .word "toString" ::
      .lp :: .decimal 16 :: .rp :: .semi :: t => some t
  | _ => none

def suffixOK : Tokens → Bool
  | [.word "result",.word "+=",.word "escape",.dot,.word "substring",.lp,.decimal 0,
      .comma,.word "escape",.dot,.word "length",.sign true,.word "hex",.dot,.word "length",
      .rp,.sign false,.word "hex",.semi,.rc,.word "return",.word "result",.semi,.rc] => true
  | _ => false

def checked : Tokens → Option (Text × Nat × Tokens)
  | .word "var" :: .word "str2" :: .gt :: .word "new" :: .word "String" :: .lp ::
      .text y :: .rp :: .semi :: .word "if" :: .lp :: .word "str1" ::
      .dot :: .word "localeCompare" :: .lp :: .word "str2" :: .rp ::
      .equal true true :: .decimal n :: .rp :: .lc :: t => do
    let .word "str1" :: .dot :: .word "localeCompare" :: .lp :: .word "str2" :: .rp ::
        .rp :: .semi :: .rc :: more ← fail t | none
    return (y,n,more)
  | _ => none

def further : Nat → Tokens → Option Checks
  | _,[] => some []
  | n+1,t => do
    let (y,k,rest) ← checked t
    return (y,k) :: (← further n rest)
  | _,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word "pairs" :: .gt :: .lb :: t => do
    let (ps,t) ← rows t.length t
    let (n,t) ← conditional (← beginLoop t)
    let helperTokens ← endLoop (← report 0 (← fail t))
    guard (suffixOK (← body (← helper helperTokens)))
    return .iterate ps n
  | .word "var" :: .word "str1" :: .gt :: .word "new" :: .word "String" :: .lp ::
      .text x :: .rp :: .semi :: t => do
    let (y,n,t) ← checked t
    return .wrappers x ((y,n) :: (← further t.length t))
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map (·.kind))

end JsProof.Test262.StringLocaleEquivalence
