import Test262DescriptorRecoveryRun

/-! A marker separates catch observations into a prefix and suffix.
The lexical catch parameter may occur only in the marker. A throw
sentinel and any diagnostic expression must be syntactically present,
but their branches cannot be reached on a successful proof. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts (Action Statement localName)
open DescriptorScripts.Parser (Reader Tokens)

def restrictedLine : Lex.Tokens → Bool
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => restrictedLine ts
  | [] => true

def closeThrow : Tokens → Option Tokens
  | .rp :: .semi :: .rc :: ts | .rp :: .rc :: ts => some ts
  | _ => none

def diagnostic : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: more => do
    if let .sign false :: rest := more then
      let (_,tail) ← DescriptorScripts.Parser.expr rest
      closeThrow tail
    else closeThrow more
  | _ => none

def failedCondition : Reader Statement
  | .word "if" :: .lp :: ts => do
    let (condition,.rp :: .lc :: body) ← DescriptorScripts.Parser.expr ts | none
    let rest ← diagnostic body
    return (.check (.negative condition),rest)
  | _ => none

def plain (ts : Tokens) := failedCondition ts <|> DescriptorScripts.Parser.statement ts

def marker (caught : String) : Reader (Option String)
  | .word "if" :: .lp :: .bang :: .lp :: .word e :: .word "instanceof" ::
    .word "TypeError" :: .rp :: .rp :: .lc :: body => do
    guard (e == caught)
    return (none,← diagnostic body)
  | .word "assert" :: .lp :: .word e :: .word "instanceof" ::
    .word "TypeError" :: .rp :: .semi :: rest => do
    guard (e == caught)
    return (none,rest)
  | .word x :: .gt :: .word e :: .word "instanceof" ::
    .word "TypeError" :: .semi :: rest => do
    guard (localName x && x != caught && e == caught)
    return (some x,rest)
  | _ => none

def protectedPart : Nat → Reader (List Action)
  | _,.rc :: tail => some ([],tail)
  | _,.word "throw" :: rest => do
    let tail ← diagnostic (.word "throw" :: rest)
    return ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (a,.semi :: tail) ← DescriptorScripts.Parser.action ts | none
    let (more,rest) ← protectedPart n tail
    return (a :: more,rest)

def uncheckedName (caught : String) (ts : Tokens) : Option (Statement × Tokens) := do
  let (s,tail) ← plain ts
  guard ((ts.take (ts.length - tail.length)).all (DescriptorFlow.avoids caught))
  return (s,tail)

theorem separate {caught ts s tail}
    (parsed : uncheckedName caught ts = some (s,tail)) :
    (ts.take (ts.length - tail.length)).all (DescriptorFlow.avoids caught) = true := by
  obtain ⟨⟨_,_⟩,_,more⟩ := Objects.Assign.bind_some_iff.mp parsed
  obtain ⟨unique,done⟩ := DescriptorScripts.guard_then.mp more
  cases done
  exact unique

def closing (caught : String) : Nat → Reader (List Statement)
  | _,.rc :: rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (s,tail) ← uncheckedName caught ts
    let (more,rest) ← closing caught n tail
    return (s::more,rest)

def recovery (caught : String) : Nat → Reader Handler
  | 0,_ => none
  | n+1,ts => do
    if let some (observed,tail) := marker caught ts then
      let (more,rest) ← closing caught n tail
      return (⟨[],observed,more⟩,rest)
    let (s,tail) ← uncheckedName caught ts
    let (next,rest) ← recovery caught n tail
    return ({next with before := s :: next.before},rest)

end JsProof.Test262.DescriptorRecovery
