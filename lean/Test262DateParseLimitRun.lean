import Test262DateCalendarReads
import Test262DateFields
import Test262Assert

/-! Numeric construction, ISO rendering and standard Date.parse each
compute their own result. Invalid expanded-year cases have no synthetic
Date and no implementation-specific fallback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateParseLimit
open Objects Objects.Dates DateDisplayRealm
open Values (Text Number)

inductive Row where
  | round (source : Text) (value : DateFields.Term)
  | rejected (source : Text)
  deriving Lean.ToExpr

abbrev Program := List Row

def consistent (s : Text) (e : Epoch) : Bool :=
  match ISO.render e with
  | some (.normal t) => decide (t = s)
  | _ => false

def Row.ok : Row → Bool
  | .round s v => (DateFields.number v).any fun x =>
      let e := TimeClip.run x
      consistent s e && decide (Canonical.parse s = some e)
  | .rejected s => decide (Canonical.parse s = some .invalid)

def check (p : Program) := p.all Row.ok

inductive Step (w : World Unit) : Row → World Unit → Prop where
  | round : DateFields.Numbered v x → TimeClip.Clips x e →
      DateRealm.Created realm w e i t → ISORead t i s →
      Harness.same (.text s) (.text s) = true →
      StaticParse t s e → DateValueSlot.ValueRead realm 18 t i e →
      (Canonical.number e).sameValue (Canonical.number e) = true →
      Step w (.round s v) t
  | bad : StaticParse w s .invalid → (Canonical.number .invalid).sameValue .nan = true →
      Step w (.rejected s) w

inductive Runs : World Unit → Program → World Unit → Prop where
  | done : Runs w [] w
  | next : Step w row t → Runs t rows u → Runs w (row::rows) u

theorem represented {s e} (ok : consistent s e = true) : ISO.render e = some (.normal s) := by
  unfold consistent at ok
  cases r : ISO.render e with
  | none => rw [r] at ok; cases ok
  | some result =>
    rw [r] at ok
    cases result with
    | normal t => rw [of_decide_eq_true (show decide (t = s) = true from ok)]
    | _ => cases ok

theorem step {w row} (pre : Ready w) (ok : Row.ok row = true) : ∃ t, Step w row t ∧ Ready t := by
  cases row with
  | rejected s =>
    exact ⟨_,.bad (pre.parsed (Canonical.parsed (of_decide_eq_true ok))) rfl,pre⟩
  | round s v =>
    rw [Row.ok] at ok
    cases arg : DateFields.number v with
    | none => rw [arg] at ok; cases ok
    | some x =>
      rw [arg] at ok
      change (consistent s (TimeClip.run x) &&
        decide (Canonical.parse s = some (TimeClip.run x))) = true at ok
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨_,_,made⟩ := DateRealm.create pre.base (TimeClip.valid x)
      have next := pre.keep made.extendsOld
      refine ⟨_,.round (DateFields.numbered arg) (TimeClip.clips x) made
        (next.isoRead made.holds (represented ok.1)) ((Harness.same_iff _ _).mpr rfl)
        (next.parsed (Canonical.parsed ok.2)) (next.valueRead made.holds) ?_,next⟩
      exact (Number.sameValue_iff _ _).mpr rfl

theorem runs {w p} (pre : Ready w) (ok : check p = true) : ∃ t, Runs w p t := by
  induction p generalizing w with
  | nil => exact ⟨_,.done⟩
  | cons a rest ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,hit,ready⟩ := step pre ok.1
    obtain ⟨_,tail⟩ := ih ready ok.2
    exact ⟨_,.next hit tail⟩

def Verified (p : Program) : Prop := ∃ t, Runs initial p t

theorem verified {p} (ok : check p = true) : Verified p := runs ready ok

end JsProof.Test262.DateParseLimit
