import Test262RegExpGlobalUpdateVisit

/-! The array length, every forEach callback and the final property
read are checked in order. The event budget follows the size of the
subject because every admitted match consumes one code unit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpGlobalUpdate
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpStrictReset (Method protocol dispatch)
open RegExpExec (lastKey)
open RegExpRecompile (number)

structure Program where
  input : Text
  site : Site
  count : Nat
  item : Text
  cursor : Nat
  deriving Lean.ToExpr

def check (p : Program) : Bool := Id.run do
  let some (x,h) := prepare p.site initial | return false
  let some (i,t) := invoke x p.input h | return false
  if p.count ≤ p.input.length ∧ read t i Assign.lengthKey (number p.count) = true then
    let some u := visit i p.count p.item t | return false
    return read u x.id lastKey (number p.cursor)
  else return false

def Verified (p : Program) :=
  ∃ x h i t u, Prepared p.site initial x h ∧ Matched x p.input h i t ∧
    Saw t i Assign.lengthKey (number p.count) ∧ Visited i p.count p.item t u ∧
    Saw u x.id lastKey (number p.cursor)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  dsimp only [Id.run,pure,Pure.pure] at ok
  split at ok
  next x h ready =>
    split at ok
    next i t sent =>
      split at ok
      next length =>
        split at ok
        next u run =>
          exact ⟨x,h,i,t,u,prepared ready,matched sent,saw length.2,visited run,saw ok⟩
        next => cases ok
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpGlobalUpdate
