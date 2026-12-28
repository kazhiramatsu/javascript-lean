import Test262RegExpTrackScope
import Test262RegExpNameAccessTerms

/-! Complete assertion rows with optional paired let declarations.
Consume all tokens. Every saved assertion must name the binding just
initialized by the matching test. Reject duplicate lexical names. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTrack
abbrev lexAll := RegExpNameScan.lexAll

namespace Parser
open RegExpNameAccess.Parser (endAssert)
open RegExpNameScan (Reader Tokens)
open Values (Text)

def tested : Reader (Text × Text)
  | .literal s [] :: .dot :: .word "test" :: .lp :: .text t :: .rp :: rest => do
    guard (pattern false s []).isSome
    return ((s,t),rest)
  | _ => none

def expected : Reader Bool
  | .comma :: .word "true" :: tail => do return (true,(← endAssert tail).2)
  | .comma :: .word "false" :: tail => do return (false,(← endAssert tail).2)
  | _ => none

def saved (name : String) : Reader Bool
  | .word "assert" :: .lp :: .word v :: tail => do
    guard (name = v)
    return (true,(← endAssert tail).2)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word v :: rest => do
    guard (name = v)
    expected rest
  | _ => none

def row (seen : List String) : Reader Row
  | .word "assert" :: .lp :: tail => do
    let ((s,t),rest) ← tested tail
    return (⟨s,t,none,true⟩,(← endAssert rest).2)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => do
    let ((s,t),rest) ← tested tail
    let (v,more) ← expected rest
    return (⟨s,t,none,v⟩,more)
  | .word "let" :: .word name :: .gt :: tail => do
    guard (Realm.scriptIdentifier name && !seen.contains name)
    let ((s,t),.semi :: check) ← tested tail | none
    let (v,more) ← saved name check
    return (⟨s,t,some name,v⟩,more)
  | _ => none

def rows : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | n+1,seen,ts => do
    let (a,tail) ← row seen ts
    let next := match a.localName with
      | none => seen
      | some name => name :: seen
    return a :: (← rows n next tail)
  | _,_,_ => none
end Parser

def parse (ts : RegExpNameScan.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length [] ts

end JsProof.Test262.RegExpTrack
