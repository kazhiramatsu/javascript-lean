import Test262StringCodeGetterSetup

/-! The stored getter really throws if invoked. It is present with
the same identity and descriptor both before and after the calls.
Every tested abrupt completion comes from the corresponding call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.StringCodeGetter
open Objects
open Values (Text)
open StringScripts (World getter raiseError user)
open StringRegExp (throwingBody)

def present (h : World) (k : Text) :=
  match (h.node target).bind (fun o => o.own (.string k)),user h getterId with
  | some (.accessor (some fn) none false false),some ⟨none,.raise⟩ => decide (fn = getterId)
  | _,_ => false

def Present (h : World) (k : Text) :=
  (∃ o, h.node target = some o ∧
    o.own (.string k) = some (.accessor (some getterId) none false false)) ∧
  Get getter h target (.string k) (.object target) 3 (raiseError h) ∧
  user h getterId = some throwingBody ∧
  StringScripts.call h (.object getterId) (.object target) [] = some (raiseError h)

theorem found (ok : present h k = true) : Present h k := by
  unfold present at ok
  cases hit : h.node target with
  | none => rw [hit] at ok; cases ok
  | some o =>
    rw [hit] at ok
    dsimp only [Option.bind] at ok
    split at ok
    next fn own body =>
      have same := of_decide_eq_true ok
      subst fn
      refine ⟨⟨o,hit,own⟩,⟨_,.own hit own,.getter⟩,body,?_⟩
      rw [StringScripts.user_call body]
      rfl
    next => cases ok

structure Program where
  name : String
  k : Text
  assertions : StringCodes.Program
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  match define p.name p.k with
  | some (.normal (.object i),h) =>
    match StringCodes.run h p.assertions with
    | some t => decide (i = target) && present h p.k && present t p.k
    | none => false
  | _ => false

def Verified (p : Program) :=
  ∃ h t, Defined p.name p.k h ∧ Present h p.k ∧
    StringCodes.Ran h p.assertions t ∧ Present t p.k

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next i h first =>
    split at ok
    next t result =>
      rw [Bool.and_eq_true,Bool.and_eq_true] at ok
      obtain ⟨⟨same,started⟩,stayed⟩ := ok
      have eq := of_decide_eq_true same
      subst i
      exact ⟨h,t,defined first,found started,StringCodes.ran result,found stayed⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.StringCodeGetter
