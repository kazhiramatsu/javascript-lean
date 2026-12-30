import Test262TemporalMonthReferenceCompute

/-!
Two objects store the same reference date. A separate constrained
call selects its own reference date. The referenceISOYear argument
is read back from the first result, never used to seed the search.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

variable {l : Layout} {xs : List Period} {x : Row} {a b : Date} {z : Year}

structure Results (xs : List Period) (l : Layout) (x : Row) (a b : Date) : Prop where
  data : TagOrder.ordinary x.fields
  arguments : ∀ code, TagOrder.ordinary (pairArgs l.system x code)
  reject : TagOrder.ordinary (outside l.system x l.excess.reject)
  constrain : TagOrder.ordinary (outside l.system x l.excess.constrain)
  supplied : ∃ z, l.system.plan x.year = some z ∧ Actual z x ∧ Extra l z x
  both : Chosen l.system xs x.code x.day a
  reference : a.year = x.referenceYear
  adjusted : Chosen l.system xs l.excess.expected 1 b

theorem derived (full : Complete l.system xs) (ok : checkRow xs l x) :
    ∃ a b, Results xs l x a b := by
  unfold checkRow at ok
  cases provider : l.system.plan x.year with
  | none => rw [provider] at ok; cases ok
  | some z =>
    rw [provider] at ok
    dsimp only at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    have shape := ok.2
    rw [room,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at shape
    have h := ok.1.2
    unfold values at h
    cases first : MonthReference.date xs x.code x.day with
    | none => rw [first] at h; cases h
    | some a =>
      cases last : MonthReference.date xs l.excess.expected 1 with
      | none => rw [first,last] at h; cases h
      | some b =>
        rw [first,last] at h
        refine ⟨a,b,shape.1.1.1.1,?_,shape.1.2,shape.2,
          ⟨z,provider,actual ok.1.1.1,extra ok.1.1.2⟩,chosen full first,
          of_decide_eq_true h,chosen full last⟩
        rintro (_|_)
        · exact shape.1.1.1.2
        · exact shape.1.1.2

theorem badCases (ok : allowed l) :
    (l.intro.all fun request => TemporalMonthBound.excluded l.system request.2) ∧
    (l.inside.all fun request => TemporalMonthBound.excluded l.system request.2) := by
  rw [allowed,Bool.and_eq_true] at ok
  unfold Layout.intro Layout.inside
  cases l.perRow with
  | false => exact ⟨ok.2,rfl⟩
  | true => exact ⟨rfl,ok.2⟩

end JsProof.Test262.TemporalMonthReference
