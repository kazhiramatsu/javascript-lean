import Test262RegExpCaseRenderingCase

/-! Evaluation on the compact spelling skips the diagnostic.
The grouped spelling reaches the throw. Its second call starts
on precisely the heap left by the first call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpCaseRendering
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings
open Strings.Casing (Direction)
open RegExpDisplay (Render Original)
open RegExpRecompile (Machine)
open RegExpReplacementRendering (compact grouped Admits admits attested)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)

structure Program where
  method : Target
  source : Text
  wanted : Text
  message : Text
  deriving Lean.ToExpr

def Calls (p : Program) (m : Machine) (i : ObjectId) (r : Render) (y : Text) :=
  (binding i).Read m.heap ∧ StringMethodLoan.Resolved p.method.site m.heap (.object i) m.heap ∧
    Returned p.method r m i y

inductive Exit where
  | normal
  | testError (message : Text)

inductive Executed (p : Program) (m : Machine) (i : ObjectId) (r : Render) : Exit → Prop
  | normal : Calls p m i r p.wanted → Executed p m i r .normal
  | failed : Calls p m i r actual → actual ≠ p.wanted →
      Calls p m i r again → Strings.allowed (p.message ++ again) = true →
      Executed p m i r (.testError (p.message ++ again))

def check (p : Program) : Bool := Id.run do
  let some (i,m) := prepare p.method p.source | return false
  let some direct := answer p.method compact m i | return false
  let some other := answer p.method grouped m i | return false
  return (decide (direct = p.wanted) && decide (other ≠ p.wanted)) &&
    (Strings.allowed p.message && Strings.allowed (p.message ++ other))

def Verified (p : Program) :=
  ∃ i m y, Prepared p.method p.source i m ∧
    Casing.Direct p.method.direction (RegExpQuotation.wrap p.source []) p.wanted ∧
    Casing.Direct p.method.direction (RegExpQuotation.wrap (grouped ⟨p.source,[]⟩) []) y ∧
    Executed p m i compact .normal ∧ Executed p m i grouped (.testError (p.message ++ y))

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases create : prepare p.method p.source with
  | none => rw [create] at ok; cases ok
  | some pair =>
    obtain ⟨i,m⟩ := pair
    rw [create] at ok
    dsimp only at ok
    cases first : answer p.method compact m i with
    | none => rw [first] at ok; cases ok
    | some x =>
      rw [first] at ok
      dsimp only at ok
      cases second : answer p.method grouped m i with
      | none => rw [second] at ok; cases ok
      | some y =>
        rw [second] at ok
        obtain ⟨both,sizes⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp both
        have eq := of_decide_eq_true yes
        subst x
        have pre := prepared create
        obtain ⟨_,_,borrow⟩ := pre.1
        have one := returned first
        have alt := returned second
        have changed : Calls p m i grouped y := ⟨borrow.name,borrow.invoked,alt⟩
        exact ⟨i,m,y,pre,input pre one,input pre alt,
          .normal ⟨borrow.name,borrow.invoked,one⟩,
          .failed changed (of_decide_eq_true no) changed (Bool.and_eq_true_iff.mp sizes).2⟩

end JsProof.Test262.RegExpCaseRendering
