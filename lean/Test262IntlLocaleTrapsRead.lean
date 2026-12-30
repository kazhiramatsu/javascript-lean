import ObjectIntlLocaleTrapsRealm
import Test262PromiseMethodLex

/-!
Parse the entire handler method, including its arguments spread,
its return line terminator, the handler kind and the matching assertion.
Both spread and the loose inequality require contiguous spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleTraps
open Values Objects


open Intl.LocaleTraps (Method Tag)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev Program := Method

namespace Read
abbrev Words := List Runtime.Lexeme

def token (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | '!','='::tail => some (.symbol (.word "!="),tail)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← token line c cs
    return p.emit line (← scan n p.after t)

def start : Words :=
  [.word "const",.word "locales",.eq,.lc,.word "length",.colon,.number 8,.comma,
   .number 1,.colon,.str Tag.us.raw,.comma,.number 3,.colon,.str Tag.de.raw,.comma,
   .number 5,.colon,.str Tag.india.raw,.comma,.number 7,.colon,.str Tag.gb.raw,.rc,.semi,
   .word "const",.word "actualLookups",.eq,.lb,.rb,.semi]

def snapshot : Method → Words
  | .read => [.word "const",.word "expectedLookups",.eq,.word "Object",.dot,.word "keys",
    .lp,.word "locales",.rp,.semi]
  | .has => []

def handler (m : Method) : Words :=
  [.word "const",.word "handlers",.eq,.lc,.word m.name,.lp,.word "obj",.comma,.word "prop",.rp,.lc,
   .word "actualLookups",.dot,.word "push",.lp,.word "prop",.rp,.semi,.word "return"]

def construct (m : Method) : Words :=
  [.word "Reflect",.dot,.word m.name,.lp,.word "...",.word "arguments",.rp,.semi,.rc,.rc,.semi,
   .word "const",.word "proxyLocales",.eq,.word "new",.word "Proxy",.lp,.word "locales",.comma,
   .word "handlers",.rp,.semi,.word "const",.word "nf",.eq,.word "new",.word "Intl",.dot,
   .word "NumberFormat",.lp,.word "proxyLocales",.rp,.semi]

def endScript (ts : Tokens) : Method → Option Tokens
  | .read => do
    let t ← take [.word "expectedLookups",.dot,.word "forEach",.lp,.word "lookup"] ts
    guard (sameLine t)
    take [.arrow,.word "assert",.lp,.word "actualLookups",.dot,.word "indexOf",.lp,.word "lookup",.rp,
       .word "!=",.minus,.number 1,.rp,.rp,.semi] t
  | .has =>
    take [.word "assert",.dot,.word "sameValue",.lp,.word "actualLookups",.dot,.word "length",.comma,
      .word "locales",.dot,.word "length",.rp,.semi,.word "for",.lp,.word "let",.word "index",
      .word "in",.word "actualLookups",.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,
      .word "actualLookups",.lb,.word "index",.rb,.comma,.word "String",.lp,.word "index",
      .rp,.rp,.semi,.rc] ts

def script (ts : Tokens) (m : Method) : Option Program := do
  let t ← take (snapshot m ++ handler m) ts
  guard (sameLine t)
  let t ← take (construct m) t
  let [] ← endScript t m | none
  return m

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale Proxy syntax"

def parse (ts : Tokens) : Option Program := do
  let t ← take Read.start ts
  Read.script t .read <|> Read.script t .has
end JsProof.Test262.IntlLocaleTraps
