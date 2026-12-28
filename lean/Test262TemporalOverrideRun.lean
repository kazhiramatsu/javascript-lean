import Test262TemporalOverrideFrame
import Test262TemporalZoneInstance

/-!
Resolve the operation after replacing the method. Only the freshly
allocated PlainTime is tested. All pre-existing properties and the
two empty logs survive for every admissible reading of the host clock.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverride
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalNow.Fixture (prop)

open ZoneString (Clock stamp)
open TemporalZone (Made store)
open TemporalNow.Fixture (realm)

def check (p : Program) :=
  decide (p.expected = Family.time) &&
    match ZoneString.parse p.zone with
    | some (.valid _) => true
    | _ => false

def Tested (s : Bool) (p : Program) (clock : Clock) :=
  ∃ (v : ZoneString.Zone) (ok : ZoneString.parse p.zone = some (.valid v)), ∃ i t,
    let x := clock .plainTime v (ZoneString.accepted ok) installed.heap.nodes.length
    Made realm .plainTime x installed i t ∧
    (∀ zs, TemporalZone.run clock realm TemporalZone.Fixture.extra .plainTime p.zone installed zs =
      some ((.normal (.object i),t),store zs i (stamp .plainTime x))) ∧
    TemporalNow.Claim.Holds s realm .plainTime t i false (.instanceOf p.expected) ∧ Unread t

def Verified (s : Bool) (p : Program) :=
  Arrays.literal (some 11) [] = some emptyArray ∧
  TemporalBuiltin.Resolved s initial.heap 0 9 (.instanceProto "PlainDateTime") ∧
  define p = some (.normal (.object 9),installed.heap) ∧
  Properties.Applied native name {getter := some (some 14)} shadow ∧
  (TemporalNow.path "plainTimeISO").Listed ∧
  TemporalBuiltin.Resolved s installed.heap realm.root realm.method (TemporalNow.path "plainTimeISO") ∧
  ∀ clock, Tested s p clock

theorem verified {p : Program} (ok : check p = true) (s : Bool) : Verified s p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨literal,target s,(replaced p).1,(replaced p).2.1,(TemporalNow.listed .plainTime).1,
    (live.read s).1,?_⟩
  intro clock
  cases valid : ZoneString.parse p.zone with
  | none => rw [valid] at ok;cases ok.2
  | some result =>
    cases result with
    | invalid => rw [valid] at ok;cases ok.2
    | valid v =>
      obtain ⟨i,t,made,ran⟩ := TemporalZone.success valid clock realm TemporalZone.Fixture.extra
        .plainTime installed
      refine ⟨v,valid,i,t,made,ran,?_,unchanged made.2.2.2.2.2.2.2⟩
      rw [ok.1];exact made.observed s live

theorem exercised {p : Program} {s : Bool} (h : Verified s p) :
    Tested s p ZoneString.exampleClock := h.2.2.2.2.2.2 _

end JsProof.Test262.TemporalOverride
