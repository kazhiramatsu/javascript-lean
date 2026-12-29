import Test262DateLocalISORealm
import Test262DateISORun

/-! The string must come from a fresh Date constructed from the difference.
The original object is still present after allocating the adjusted one. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateLocalISO
open Objects Objects.Dates
open DateISORealm (realm)

structure Program where
  fields : List DateFields.Term
  expected : Values.Text
  deriving Lean.ToExpr

def check (p : Program) :=
  match DatePrecision.construct p.fields with
  | some (.finite n) => exact n &&
    (ISO.render (.finite n)).any (DateISO.matchesResult (.text p.expected))
  | _ => false

def Verified (p : Program) : Prop :=
  ∃ n i w j t out, DatePrecision.Constructed p.fields (.finite n) ∧
    DateRealm.Created realm initial (.finite n) i w ∧ Adjusted w i n ∧
    DateRealm.Created realm w (.finite n) j t ∧ i ≠ j ∧
    t.internal i = some (.finite n) ∧ DateISORealm.Resolves t j ∧
    ISO.Steps t (.object j) out ∧ DateISO.Observed t (.text p.expected) out

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases original : DatePrecision.construct p.fields with
  | none => rw [original] at ok; cases ok
  | some e =>
    rw [original] at ok
    cases e with
    | invalid => cases ok
    | finite n =>
      change (exact n && (ISO.render (.finite n)).any
        (DateISO.matchesResult (.text p.expected))) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨small,seen⟩ := ok
      obtain ⟨built,valid⟩ := DatePrecision.constructed original
      obtain ⟨i,w,first⟩ := DateRealm.create ready.utc.base valid
      have now := ready.keep first.extendsOld
      obtain ⟨j,t,second⟩ := DateRealm.create now.utc.base valid
      have after := now.utc.keep second.extendsOld
      have distinct : i ≠ j := by
        intro eq
        have h := second.fresh
        rw [← eq,first.holds.node] at h
        cases h
      have retained := (second.extendsOld.2 _ _ first.holds.node).2.trans first.holds.slot
      cases got : ISO.render (.finite n) with
      | none => rw [got] at seen; cases seen
      | some out =>
        rw [got] at seen
        exact ⟨_,_,_,_,_,_,built,first,adjusted now first.holds small,second,
          distinct,retained,after.bound second.holds,
          ISO.sound ((ISO.present second.holds.slot).trans got),DateISO.observed after seen⟩

end JsProof.Test262.DateLocalISO
