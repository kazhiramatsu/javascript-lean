import Test262TemporalInfinity
import FlowTemporalInvalidCompare

/-!
Comparison uses two argument orders. Only the order with a valid
object first copies that object before the invalid numeric field can
be read. A comparison always checks the fixed operand's slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalInvalidComposition (ready ready_iff prior prior_iff prior_run prior_preserves test_step)

def before (r : TemporalInvalid.Realm) (p : TemporalInfinity.Program)
    (i : ObjectId) (a : Trial) : Code S Unit :=
  seq (ensure (decide (a.second = true → p.site.op = .compare))) <|
    if p.site.op = .compare then seq (ready r p.site.family i) (prior r i (!a.second))
    else .done ()

theorem before_iff : Runs sys (before r p i a) w () t ↔ Prior r p i a w t := by
  rw [before,test_step,decide_eq_true_eq,Prior]
  refine and_congr_right fun tag => ?_
  by_cases cmp : p.site.op = .compare
  · rw [ite_eq_left cmp,seq_iff]
    constructor
    · rintro ⟨_,test,copy⟩
      obtain ⟨valid,rfl⟩ := ready_iff.mp test
      exact ⟨fun _ => valid,(prior_iff valid).mp copy⟩
    · rintro ⟨good,copy⟩
      exact ⟨_,ready_iff.mpr ⟨good cmp,rfl⟩,prior_run copy⟩
  · have first := Bool.eq_false_iff.mpr (fun h => cmp (tag h))
    rw [ite_eq_right cmp,first,Bool.not_false]
    constructor
    · intro ran; cases ran; exact ⟨fun h => False.elim (cmp h),.first⟩
    · rintro ⟨_,h⟩; cases h; exact .done

theorem before_state (ok : Prior r p i a w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  refine ⟨prior_preserves ok.2.2,?_⟩
  have h := ok.2.2
  generalize (!a.second) = flag at h
  cases h with
  | first => rfl
  | second _ made valid =>
    rw [World.create,valid.1] at made
    cases made; rfl

end JsProof.Test262.TemporalInfinityComposition
