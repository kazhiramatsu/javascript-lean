import FlowTemporalInfinityGetter
import FlowTemporalInfinityProbe
import FlowTemporalInvalidThrow

/-!
Data read from the failing field selects the conversion. Check both
the returned number and its observed conversion log. A monitored
conversion adds one unbranded function and a direct number adds none.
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

open TemporalInvalidComposition (test_step catchRange catch_iff)

def after (w : World S) (monitor : Bool) : World S := if monitor then w.push {} none else w

theorem after_preserves (w : World S) (monitor : Bool) :
    w.extendsHeap (after w monitor) ∧ (after w monitor).symbol = w.symbol := by
  cases monitor
  · exact ⟨World.unchanged _,rfl⟩
  · exact ⟨World.push_preserves _ _ _,rfl⟩

def toNumber (q : Hook) : V → Code S (Number × Log)
  | .primitive (.number n) => .done (n,[])
  | .object i => seq (ensure (decide (q.receiver = i))) (observe q [])
  | _ => .blocked "expected a numeric field or its observer"

theorem numeric (sampled : Probe r sym k sign w monitor v u) (later : u.extendsHeap y) :
    Runs sys (toNumber (sensor r sym k sign w) v) y
        (sign.number,expected k monitor) (after y monitor) ∧
      Convert sym k sign y v (after y monitor) (expected k monitor) := by
  cases monitor with
  | false => cases sampled; exact ⟨.done,.direct⟩
  | true =>
    obtain ⟨rfl,installed⟩ := monitored sampled
    have ready := installed.read.preserved later
    exact ⟨test_step.mpr ⟨decide_eq_true rfl,observed ready []⟩,
      .object ready rfl rfl rfl (NumberHook.observed ready [])⟩

def requireRange (r : TemporalInvalid.Realm) (sign : Sign) (events : Log)
    (pair : Number × Log) : Code S Unit :=
  seq (ensure (decide (pair.1 = sign.number))) <|
  seq (ensure (decide (pair.2 = events))) <|
  seq (ensure pair.1.finiteUnits.isNone) (catchRange r)

theorem range_iff {events : Log} :
    Runs sys (requireRange r sign events (sign.number,events)) d () t ↔
      TemporalInvalid.Caught r d t := by
  rw [requireRange,test_step,test_step,test_step,catch_iff]
  dsimp only
  rw [sign.notFinite,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => h.2.2.2,fun h => ⟨rfl,rfl,rfl,h⟩⟩

theorem abrupt (sign : Sign) (r : TemporalInvalid.Realm) (d : World S) :
    ∀ rest, gate r d sign.number rest = TemporalInvalid.raiseRange r d := by
  intro rest
  rw [gate,sign.notFinite]; rfl

end JsProof.Test262.TemporalInfinityComposition
