import Test262RegExpCallbackTerms

/-! The result object and regexp may be declared before the callback.
A direct literal instead evaluates after the callback declaration.
The source must end at the corresponding completed assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpCallback
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open RegExpProtocol.Parser (computed assertion error)
open Values (Text)

abbrev Binding := String × Site

def source (bound : Option Binding) (word : String) : Option Site := do
  match bound with
  | none => return .inline (← RegExpSyntax.literal word)
  | some (name,site) =>
    guard (word = name)
    return site

def call (bound : Option Binding) (name : String) : Reader (Site × Text)
  | .word rx :: xs => do
    let site ← source bound rx
    let .lp :: .text s :: .comma :: .word fn :: .rp :: rest ← computed .replace xs | none
    guard (fn = name)
    return ((site,s),rest)
  | _ => none

def observe (bound : Option Binding) (name : String) (b : Body) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word ctor :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((site,s),tail) ← call bound name xs
    let [] ← close none (← blockEnd tail) | none
    return ⟨site,b,s,.failure (← error ctor)⟩
  | .word "assert" :: .dot :: .word methodName :: .lp :: xs => do
    let ((site,s),.comma :: tail) ← call bound name xs | none
    let (expected,[]) ← assertion methodName tail | none
    return ⟨site,b,s,expected⟩
  | _ => none

def read (ts : Tokens) : Option Program := do
  if let .word "var" :: .word _ :: .gt :: .word _ :: .semi ::
      .word "var" :: .word captured :: _ := ts then
    let ((rx,p,f),tail) ← RegExpResult.Parser.header ts
    guard (!fixed.contains rx && !fixed.contains captured)
    let ((name,b),rest) ← declaration [rx,captured] tail
    return ← observe (some (rx,.overrideExec p f)) name b rest
  let ((name,b),rest) ← declaration [] ts
  observe none name b rest

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCallback
