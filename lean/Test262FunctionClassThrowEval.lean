import Test262FunctionClassThrowSyntax

/-! Only one fresh foreign global can be requested. Its indirect
eval has no access to caller locals. No generated nested expression
contains an eval, function call, decorator or field initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)
open Assign (bind_some_iff)

def interpret (pieces : Pieces) : Option Form := do
  if Strings.allowed pieces.head then
    let s ← cat pieces.head pieces.tail
    let cs := s.map Char.ofNat
    if (decide (cs.map Char.toNat = s) && s.all (· < 128)) then
      let tokens ← DataViewNumericScan.scan 0 false [] cs.length cs
      if guarded tokens then complete (tokens.map Lex.Token.kind) else none
    else none
  else none

def Evaluated (pieces : Pieces) (form : Form) :=
  ∃ s cs ts, Joined pieces.head pieces.tail s ∧
    List.map Char.toNat cs = s ∧ s.all (· < 128) = true ∧
    DataViewNumericScan.scan 0 false [] cs.length cs = some ts ∧ guarded ts = true ∧
    complete (ts.map Lex.Token.kind) = some form

theorem evaluated (ok : interpret pieces = some form) : Evaluated pieces form := by
  unfold interpret at ok
  split at ok
  next allowed =>
    obtain ⟨s,plus,rest⟩ := bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next good =>
      obtain ⟨text,ascii⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨ts,scanned,last⟩ := bind_some_iff.mp rest
      split at last
      next line =>
        exact ⟨s,_,ts,joined allowed plus,of_decide_eq_true text,ascii,scanned,line,last⟩
      next => cases last
    next => cases rest
  next => cases ok

inductive Route where
  | declaration
  | eval (bundle : Pieces) (teAlias : Bool)
  deriving Lean.ToExpr

def Route.site : Route → Origin
  | .declaration => .caller
  | .eval .. => .other

def Route.resolve : Route → Option Form
  | .declaration => some (.implicit "C")
  | .eval src _ => interpret src

inductive Resolves : Route → Form → Prop where
  | declaration : Resolves .declaration (.implicit "C")
  | eval : Evaluated src form → Resolves (.eval src alias) form

theorem resolved {route : Route} (ok : route.resolve = some form) : Resolves route form := by
  cases route with
  | declaration => cases ok; exact .declaration
  | eval => exact .eval (evaluated ok)

end JsProof.Test262.FunctionClassThrow
