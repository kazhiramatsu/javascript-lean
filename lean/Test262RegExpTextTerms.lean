import Test262RegExpTextRun
import Test262GlobalNames

/-! Every bound reference must refer to the declared var. Every
literal must parse into the full, case-sensitive Unicode engine. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText.Parser
open RegExpNameScan (Tokens Reader)
open RegExpSetSite (Literal expectation finish)

def binding : Reader Binding
  | .word "var" :: .word k :: .gt :: .word "String" :: .dot ::
      .word "fromCharCode" :: .lp :: .decimal n :: .rp :: .semi :: ts => do
    guard (Realm.scriptIdentifier k ∧ n ≤ 2^53)
    return (⟨k,n⟩,ts)
  | _ => none

def subject (k : String) : Reader Input
  | .text s :: ts => some (.literal s,ts)
  | .word name :: ts => if name = k then some (.named k,ts) else none
  | _ => none

def source : Reader Literal
  | .literal p f :: ts => do
    let .full _ ← RegExpCodePoint.compile p f | none
    return (⟨p,f⟩,ts)
  | _ => none

def item (k : String) : Reader Input
  | .lb :: .decimal 0 :: .rb :: .comma :: ts => do
    let (x,tail) ← subject k ts
    return (x,← finish tail)
  | _ => none

def literalCall (k : String) (plain : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let (x,.dot :: .word fn :: .lp :: xs) ← source ts | none
  let (arg,.rp :: rest) ← subject k xs | none
  match fn with
  | "test" =>
    let (b,tail) ← expectation plain rest
    return (⟨x,arg,.test b⟩,tail)
  | "exec" =>
    guard (!plain)
    let (e,tail) ← item k rest
    return (⟨x,arg,.exec e⟩,tail)
  | _ => none

def textCall (k : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (arg,.dot :: .word fn :: .lp :: xs) ← subject k ts | none
  let (x,.rp :: rest) ← source xs | none
  match fn with
  | "match" =>
    let (e,tail) ← item k rest
    return (⟨x,arg,.matching e⟩,tail)
  | "search" =>
    let .comma :: .decimal n :: tail := rest | none
    guard (n ≤ 2^53)
    return (⟨x,arg,.search n⟩,← finish tail)
  | _ => none

end JsProof.Test262.RegExpText.Parser
