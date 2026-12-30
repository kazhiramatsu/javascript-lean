import Test262TemporalMonthCapLex

/-!
Derive the observed fields and the impossibility of the rejected
day from the provider, separately from allocating any result object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}

def InputCode (s : Civil.System) (a : Entry) (q : Query) :=
  ∀ y, q.year = some y → Ordinal s y a.code.number q.day a.code

theorem matched (ok : matching s a q) : InputCode s a q := by
  intro y hy
  unfold matching at ok
  rw [hy] at ok
  exact ordinal ok

theorem initial (full : Complete s xs) (ok : checkFirst s xs a q) :
    TagOrder.ordinary (args s a q) ∧ InputCode s a q ∧
    ∃ v, Resolution s xs a.code q.day 1972 v := by
  rw [checkFirst,Bool.and_eq_true,Bool.and_eq_true] at ok
  cases h : resolve xs a.code q.day 1972 with
  | none =>
    have someDay := ok.2
    rw [h] at someDay
    cases someDay
  | some v => exact ⟨ok.1.1,matched ok.1.2,v,resolved full h⟩

structure Derived (s : Civil.System) (xs : List Period) (k : Kind) (a : Entry) : Prop where
  accepts : k.admits a
  binding : TagOrder.ordinary (rowFields k a)
  start : k.before.all (checkFirst s xs a)
  normal : TagOrder.ordinary (args s a (point (k.days a)))
  over : TagOrder.ordinary (args s a (point (k.days a+1)))
  limit : ∃ v, Boundary s xs a.code (k.days a) (firstYear a) v

theorem derived (full : Complete s xs) (ok : checkRow s xs k a) : Derived s xs k a := by
  unfold checkRow at ok
  dsimp only at ok
  repeat rw [Bool.and_eq_true] at ok
  have top := of_decide_eq_true ok.1.2
  obtain ⟨⟨⟨⟨⟨⟨h,b⟩,c⟩,d⟩,e⟩,_⟩,found⟩ := ok
  refine ⟨h,b,c,d,e,?_⟩
  cases hit : resolve xs a.code (k.days a) (firstYear a) with
  | none => rw [hit] at found; cases found
  | some v => exact ⟨v,boundary (resolved full hit) top⟩

end JsProof.Test262.TemporalMonthCap
