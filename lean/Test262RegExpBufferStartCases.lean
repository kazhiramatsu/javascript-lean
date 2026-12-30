import Test262RegExpBufferStartReplace

/-! The only local name is re. A separate assignment to re requires a
prior declaration, and the right hand side always creates a new literal.
Live identity is only observable through that binding. All uses of each
identity form one complete sequence in a block. Later blocks cannot read a previous receiver before rebinding it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (holder index Pristine Frame Created Built recognized recognize)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpTemplate (path text initial site)
open StringFlags (prototype)
open StringMatchIterator (builtinExec)

open RegExpBufferTable (Query good Passed passed)
abbrev Scope := Bool

inductive Block where
  | ask (q : Query)
  | update (declares : Bool) (r : Pattern) (rs : List Attempt)
  | swap (call : Replace)
  deriving Lean.ToExpr, Repr, DecidableEq

abbrev Program := List Block

def step (x : Scope) : Block → Option Scope
  | .ask q => if good .start {} q then some x else none
  | .update decl r rs => if (decl || x) && series r rs then some true else none
  | .swap a => if replace a then some x else none

inductive Step : Scope → Block → Scope → Prop where
  | query : Passed .start {} q → Step x (.ask q) x
  | updates : (decl || x) = true → Series r rs → Step x (.update decl r rs) true
  | replace : Replaced a → Step x (.swap a) x

theorem stepped {x b y} (ok : step x b = some y) : Step x b y := by
  unfold step at ok
  split at ok
  next =>
    split at ok
    next yes => cases ok;exact .query (passed yes)
    next => cases ok
  next =>
    split at ok
    next yes =>
      cases ok
      obtain ⟨declared,hits⟩ := Bool.and_eq_true_iff.mp yes
      exact .updates declared (played hits)
    next => cases ok
  next =>
    split at ok
    next yes => cases ok;exact .replace (replaced yes)
    next => cases ok

end JsProof.Test262.RegExpBufferStart
