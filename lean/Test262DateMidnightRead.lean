import Test262DateMidnightObserve
import Test262RegExpPastEndScan

/-! Both origins use exact integral year, month and day. Signs are
retained on the expected numbers, in particular on -0. The two lexical
bindings are distinct and never shadow globals or each other. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateMidnight
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (world table)
open DateSetter (Birth)
open DateFields (result)

abbrev lexAll := RegExpPastEndScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  localGroup : Group
  utcGroup : Group
  deriving Lean.ToExpr

def parts : Tokens → Option (Parts × Tokens)
  | .decimal y :: .comma :: .decimal m :: .comma :: .decimal d :: .rp :: rest => do
    guard (y ≤ 280000 && m ≤ 240 && d ≤ 10000)
    return (⟨y,m,d,0,0,0,0⟩,rest)
  | _ => none

def source : Tokens → Option (Birth × Tokens)
  | .word "Date" :: .dot :: .word "UTC" :: .lp :: tail => do
    let (p,.rp :: rest) ← parts tail | none
    return (.utc p,rest)
  | tail => do
    let (p,rest) ← parts tail
    return (.direct (.fields p),rest)

def expected : Tokens → Option (Number × Tokens)
  | .sign neg :: .decimal n :: tail => do
    guard (n ≤ 9007199254740991)
    return (DateFields.whole neg n,tail)
  | .decimal n :: tail => do
    guard (n ≤ 9007199254740991)
    return (.ofNat n,tail)
  | _ => none

def readings (name : String) : Nat → Tokens → Option (List Reading × Tokens)
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word self :: .dot :: .word property :: .lp :: .rp :: .comma :: rest => do
      guard (self == name)
      let .get utc f ← Method.read property | none
      let (value,.rp :: .semi :: after) ← expected rest | none
      let (rs,tail) ← readings name k after
      return (⟨utc,f,value⟩ :: rs,tail)
  | _,tail => some ([],tail)

def beforeEpoch (name : String) : Tokens → Option (Bool × Tokens)
  | .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word self :: .dot :: .word "getTime" :: .lp :: .rp :: .word "<" ::
    .decimal 0 :: .comma :: .word flag :: .rp :: .semi :: rest => do
      guard (name == self && (flag == "true" || flag == "false"))
      return (flag == "true",rest)
  | _ => none

def group (name : String) : Tokens → Option (Group × Tokens)
  | .word "let" :: .word ident :: .gt :: .word "new" :: .word "Date" :: .lp :: rest => do
    guard (name == ident)
    let (birth,t) ← source rest
    let (neg,s) ← beforeEpoch name t
    let (rs,tail) ← readings name 12 s
    guard (!rs.isEmpty)
    return (⟨birth,neg,rs⟩,tail)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let (a,t) ← group "date" (ts.map Lex.Token.kind)
  let (b,[]) ← group "utc" t | none
  return ⟨a,b⟩

end JsProof.Test262.DateMidnight
