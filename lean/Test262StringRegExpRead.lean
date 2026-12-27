import Test262StringRegExpScan
import Test262StringRegExpRun

/-! Each declaration is consumed by exactly its own optional mutation
and its own observed method call. No capture, shadowing, assignment,
arbitrary getter source or use of a previous local is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringRegExp
abbrev lexAll := StringRegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open BoxedMethod.Parser (callback)

def literal : Reader Literal
  | .word "/./" :: .semi :: rest => some (.dot,rest)
  | .lc :: .rc :: .semi :: rest => some (.ordinary,rest)
  | _ => none

def attributes : Reader Attribute
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (.raise,rest) ← StringScripts.Parser.exit xs | none
    return (.throwing,rest)
  | .word "value" :: .colon :: .word "undefined" :: xs => some (.undef,xs)
  | _ => none

def change (name : String) : Reader (Option Attribute)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word target :: .comma ::
      .word "Symbol" :: .dot :: .word "match" :: .comma :: .lc :: xs => do
    guard (name = target)
    let (attr,.rc :: .rp :: .semi :: tail) ← attributes xs | none
    return (some attr,tail)
  | xs => some (none,xs)

def assertion (name : String) (source : Literal) (attr : Option Attribute) : Reader Block
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word expected :: .comma :: xs => do
    let .text s :: .dot :: .word key :: .lp :: .word subject :: .rp :: more ←
      callback xs | none
    guard (subject = name)
    let m ← StringSearch.library.method key
    guard m.guarded
    let rest ← close none (← blockEnd more)
    return (⟨source,attr,m,s,← StringScripts.Parser.error expected⟩,rest)
  | _ => none

def blocks : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | n+1,used,.word kw :: .word name :: .gt :: xs => do
    guard ((kw = "var" ∨ kw = "let" ∨ kw = "const") ∧ JsProof.Test262.Realm.scriptIdentifier name ∧
      !used.contains name)
    let (source,more) ← literal xs
    let (attr,tail) ← change name more
    let (block,rest) ← assertion name source attr tail
    return block :: (← blocks n (name :: used) rest)
  | _,_,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  Parser.blocks ts.length [] (StringScripts.Parser.kinds false ts)

end JsProof.Test262.StringRegExp
