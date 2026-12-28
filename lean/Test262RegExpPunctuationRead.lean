import Test262RegExpPunctuationRun

/-! Complete Script grammar with a checked constructor pattern
expression. A fixed literal can replace the fresh indexed read in
the last assertion. Require the exact backslash and global flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpPunctuation
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open RegExpSweep (Names)

def subscript (x : Names) : Tokens → Option Tokens
  | .word s :: .lb :: .word k :: .rb :: ts => do
    guard (s = x.source ∧ k = x.counter)
    return ts
  | _ => none

def header (subject : String) : Reader Names
  | .word "for" :: .lp :: .word "var" :: .word k :: .gt :: .decimal 0 :: .semi ::
      .word left :: .logical .coalesce :: .word s :: .dot :: .word "length" ::
      .semi :: .question :: .word right :: .rp :: .lc ::
      .word "var" :: .word arr :: .gt :: ts => do
    guard (s = subject ∧ left = k ∧ right = k ∧ Realm.scriptIdentifier k ∧ Realm.scriptIdentifier arr)
    return (⟨subject,arr,k⟩,ts)
  | _ => none

def constructorCall (x : Names) : Tokens → Option Tokens
  | .word "new" :: .word "RegExp" :: .lp :: .text [92] :: .sign false :: ts => do
    let .comma :: .text [103] :: .rp :: .dot :: .word "exec" :: .lp ::
        .word s :: .rp :: .semi :: tail ← subscript x ts | none
    guard (s = x.source)
    return tail
  | _ => none

def nonNull (x : Names) : Reader (Option Text)
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp ::
      .word arr :: .comma :: .word "null" :: ts => do
    guard (arr = x.regexp)
    match ts with
    | .rp :: .semi :: tail => return (none,tail)
    | .comma :: .text m :: .sign false :: rest =>
      let .rp :: .semi :: tail ← subscript x rest | none
      return (some m,tail)
    | _ => none
  | _ => none

def expected (x : Names) : Tokens → Option (Option Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word arr ::
      .lb :: .decimal 0 :: .rb :: .comma :: ts => do
    guard (arr = x.regexp)
    if let [.text value,.rp,.semi,.rc] := ts then return some value
    let [.rp,.semi,.rc] ← subscript x ts | none
    return none
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,input),tail) ← RegExpSweep.Parser.subject (ts.map (·.kind))
  let (x,body) ← Parser.header name tail
  let (msg,last) ← Parser.nonNull x (← Parser.constructorCall x body)
  let p : Program := ⟨x,input,msg,← Parser.expected x last⟩
  guard (admissible p)
  return p

theorem wrong (ok : parse ts = some p) (bad : check p = false) :
    Disagrees p.expected p.input.value ∧ ¬ Verified p := by
  unfold parse at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,_,more⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨d,e⟩,_,rest⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,_,done⟩ := Objects.Assign.bind_some_iff.mp last
  obtain ⟨_,_,tail⟩ := Objects.Assign.bind_some_iff.mp done
  dsimp only [guard] at tail
  split at tail
  next yes => cases tail;exact rejected yes bad
  next => cases tail

end JsProof.Test262.RegExpPunctuation
