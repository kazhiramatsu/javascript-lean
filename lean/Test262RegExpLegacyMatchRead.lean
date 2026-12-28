import Test262RegExpLegacyMatchRun
import Test262RegExpUnicodeScan

/-! Direct test/exec and saved results. A single var declaration can
appear after earlier calls. No statement before the declaration reads
the global, and every result assignment is immediately observed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpLegacyMatch
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open RegExpLiteral (Goal)
open RegExpLiteral.Parser (field invoke)
open BigIntMethod.Parser (close)
open TypedArrayBrands (Reader Tokens)

def legal (s : String) := Realm.scriptIdentifier s &&
  !["Infinity","undefined","NaN","Number","assert","eval","arguments"].contains s

def expect : Reader Goal
  | .comma :: ts => do
    let (want,tail) ← BoxedMethod.Parser.literal ts
    return (.same want,← close none tail)
  | ts => do
    let (k,.comma :: xs) ← field ts | none
    let (want,tail) ← BoxedMethod.Parser.literal xs
    return (.field k want,← close none tail)

def saved (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  let ((p,m,d),.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word ref :: xs) ← invoke RegExpLegacy.literal none ts | none
  guard (name = ref)
  let (g,tail) ← expect xs
  return (⟨p,⟨m,d,g⟩,true⟩,tail)

def direct : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ((p,m,d),xs) ← invoke RegExpLegacy.literal none ts
    let (g,tail) ← expect xs
    return (⟨p,⟨m,d,g⟩,false⟩,tail)
  | .word "assert" :: .lp :: ts => do
    let (b,xs) := match ts with | .bang :: tail => (false,tail) | _ => (true,ts)
    let ((p,.test,d),tail) ← invoke RegExpLegacy.literal none xs | none
    return (⟨p,⟨.test,d,.same (.flag b)⟩,false⟩,← close none tail)
  | _ => none

def row (name : Option String) : Reader Row
  | .word k :: .gt :: xs => do
    guard (name = some k)
    saved k xs
  | xs => direct xs

def program : Nat → Option String → Tokens → Option Program
  | _,name,[] => some ⟨name,[]⟩
  | n+1,none,.word "var" :: .word k :: .semi :: xs => do
    guard (legal k && !xs.isEmpty)
    program n (some k) xs
  | n+1,none,.word "var" :: .word k :: .gt :: xs => do
    guard (legal k)
    let (r,tail) ← saved k xs
    let p ← program n (some k) tail
    return ⟨p.name,r::p.rows⟩
  | n+1,name,xs => do
    let (r,tail) ← row name xs
    let p ← program n name tail
    return ⟨p.name,r::p.rows⟩
  | 0,_,_ => none
end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.program ts.length none (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpLegacyMatch
