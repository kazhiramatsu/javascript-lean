import Test262StringNonCallableRun

/-! A closed ordinary helper with a captured scalar and a per-call
counter. Bindings cannot shadow any intrinsic or cross scopes. A
nullish result would select the fallback, outside this profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17500

namespace JsProof.Test262.StringNonCallable
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open Strings.Protocol (Method)

structure Names where
  helper : String
  value : String
  re : String
  reads : String

def header : Reader (Method × Values.Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word "String" :: .dot :: .word "prototype" :: .dot :: .word name ::
      .comma :: .text expected :: xs => do
    let m ← StringHook.Parser.method name
    guard m.global
    return ((m,expected),← close none xs)
  | _ => none

def locals : Reader (Names × StringFlags.Literal)
  | .word "function" :: .word helper :: .lp :: .word param :: .rp :: .lc ::
      .word "var" :: .word alias :: .gt :: xs => do
    let (rx,.semi :: .word "var" :: .word count :: .gt :: .decimal 0 ::
        .semi :: tail) ← StringFlags.Parser.token xs | none
    guard (rx.codes.contains 103 && StringHook.Parser.fresh [helper,param,alias,count])
    return ((⟨helper,param,alias,count⟩,rx),tail)
  | _ => none

def install (m : Method) (names : Names) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj :: .comma ::
      .word "Symbol" :: .dot :: .word hook :: .comma :: .lc :: .word "get" :: .colon ::
      .word "function" :: .lp :: .rp :: .lc :: more => do
    guard (obj = names.re ∧ Symbols.lookup hook = some (StringEdition.identifierOf m.hook))
    let .word "return" :: .word arg :: tail ← StringHook.Parser.tick names.reads more | none
    guard (arg = names.value)
    StringFlags.Parser.closeDescriptor (← blockEnd tail)
  | _ => none

def body (m : Method) (names : Names) (rx : StringFlags.Literal) : Reader Body := fun ts => do
  let (b,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
    .comma :: .decimal n :: xs) ← StringFlags.Parser.assertion (some (names.re,rx)) .none ts | none
  let .typeError := b.expected | none
  guard (b.method = m ∧ b.extra = .undef ∧ name = names.reads ∧ n ≤ 9007199254740991)
  let .rc :: rest ← close none xs | none
  return (⟨rx,m,b.subject,n⟩,rest)

def arg : Reader Arg
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | ts => do
    let (d,rest) ← BoxedMethod.Parser.literal ts
    let a := Arg.datum d
    guard a.supported
    return (a,rest)

def calls (helper : String) : Nat → Tokens → Option (List Arg)
  | _,[] => some []
  | n+1,.word name :: .lp :: ts => do
    guard (name = helper)
    let (x,.rp :: .semi :: tail) ← arg ts | none
    return x :: (← calls helper n tail)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((m,label),xs) ← Parser.header (ts.map (·.kind))
  let ((names,rx),tail) ← Parser.locals xs
  let (body,rest) ← Parser.body m names rx (← Parser.install m names tail)
  let first :: others ← Parser.calls names.helper ts.length rest | none
  return ⟨label,body,first :: others⟩

end JsProof.Test262.StringNonCallable
