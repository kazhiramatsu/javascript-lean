import Test262RegExpSpaceLoopTerms

/-! The two expectations are a read of the current input and a
literal. Require the same loop cursor in both diagnostic strings.
Only complete, supported Scripts reach the verdict. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSpaceLoop
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)

def assertion (x : Names) : Reader (Lex.Kind × Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word result :: .comma ::
      expected :: .comma :: .text message :: .sign false :: .word counter ::
      .rp :: .semi :: .rc :: ts => do
    guard (result = x.result ∧ counter = x.cursor)
    return ((expected,message),ts)
  | _ => none

def scriptBody (ts : Tokens) : Option Program := do
  let (x,ts) ← names ts
  let (table,ts) ← entries ts.length ts
  let (bound,ts) ← counter x ts
  let (first,ts) ← skipped x ts
  let (second,ts) ← skipped x ts
  let (template,ts) ← substitution x (← build x ts)
  let ((.word subject,yes),.word "else" :: .lc :: ts) ← assertion x (← compare x ts) | none
  guard (subject = x.subject)
  let ((.text expected,no),[.rc]) ← assertion x ts | none
  return ⟨x,⟨table,bound,first,second,template,expected,yes,no⟩⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.scriptBody (ts.map (·.kind))
  guard (supported p)
  return p

theorem accepted (ok : parse ts = some p) : supported p = true := by
  unfold parse at ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp ok
  dsimp only [guard] at last
  split at last
  next valid => cases last;exact valid
  next => cases last

theorem verdict (ok : parse ts = some p) : check p = true ↔ Verified p :=
  exact_verdict (accepted ok)

theorem replay_failure (ok : parse ts = some p) (bad : check p = false) :
    ∃ j, History p (some j) ∧ Active p.loop j ∧ actual p.loop j ≠ want p.loop j ∧
      ∀ k, k < j → CorrectAt p.loop k := by
  obtain ⟨j,done⟩ := refuted (accepted ok) bad
  obtain ⟨_,hit,diff,earlier⟩ := done.2.1
  exact ⟨j,done,hit,diff,fun k => earlier k (Nat.zero_le _)⟩

end JsProof.Test262.RegExpSpaceLoop
