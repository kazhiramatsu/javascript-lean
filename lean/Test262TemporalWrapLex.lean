import Test262TemporalWrapSyntax

/-!
Template text is printable ASCII with one interpolation and a final
closing parenthesis. An escape, a stray dollar sign, or an extra template
span leaves no token. Ordinary strings still use the shared JS lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


namespace Parser
open TemporalLex (Tokens)
open TemporalMatrix.Parser (consume)

def message : List Char → Option (Text × List Char)
  | [] => none
  | '$'::cs => do
    let t ← consume (bytes "{largestUnit})`") cs
    return ([],t)
  | c::cs => do
    guard (c != '`' && c != '\\' && decide (32 ≤ c.toNat ∧ c.toNat < 127))
    let (s,t) ← message cs
    return (c.toNat :: s,t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (s,t) ← message cs
    return ⟨.js (.word "#unitMessage"),line⟩ ::
      ⟨.js (.str s),false⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

end Parser

end JsProof.Test262.TemporalWrap
