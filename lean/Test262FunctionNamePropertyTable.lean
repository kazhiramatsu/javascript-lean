import Test262FunctionNamePropertyLex

/-! The closing comma in each entry is mandatory. The lexer operates on
each side of the substitution separately. The last token before each
hole is a colon. There are no token-merging or ASI positions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

open FunctionNameAssignment (Pieces parts Spliced spliced)

def scan (s : Text) :=
  Numeral.Scanner.Stream.scan piece (s.length+1) false (s.map Char.ofNat)

def entry (intro : List Lexeme) (k : Name) (raw : Text) : Option Unit := do
  let [] ← take (intro ++ k.definition ++ [Lexeme.colon]) (← scan raw) | none
  return ()

def rows : List Name → List Text → Option Unit
  | [],[tail] => do
    let [] ← take [.comma,.rc,.rp] (← scan tail) | none
    return ()
  | k::ks,t::ts => do
    let _ ← entry [.comma] k t
    rows ks ts
  | _,_ => none

def grammar (p : Pieces) : Option Unit := do
  let _ ← entry [.lp,.lc] .prop p.head
  rows labels.tail p.more

def accepts (s : Text) : Option Unit := do
  guard (s.length ≤ 2048)
  grammar (← parts s)

theorem template {s} (ok : accepts s = some u) (code : Text) :
    ∃ p, grammar p = some u ∧ Spliced s code (p.expand code) := by
  obtain ⟨_,_,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,hit,done⟩ := Assign.bind_some_iff.mp next
  exact ⟨_,done,spliced hit code⟩

end JsProof.Test262.FunctionNameProperty
