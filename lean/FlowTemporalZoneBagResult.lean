import FlowTemporalZoneBagMeasure

/-!
Orient comparisons by the actual operand order. The create and
zero cases bind a JS value. Equality checks both the coordinate and
the zone. Only the since and until paths allocate a Duration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)


inductive Answer (j : ObjectId) (strict : Bool) (rev : Bool) (x : Text) (z : Zone) (n : Int)
    (r : Realm) (w t : World S) :
    TemporalZoneBag.Kind → Option Point → TemporalZoneBag.Goal → Prop where
  | label {expected : Expected} {name : String} :
      Bound strict name (.object j) → ZoneString.label z = expected.value x → w = t →
      Answer j strict rev x z n r w t .create none (.label name expected)
  | zero {p : Point} {name : String} : Bound strict name (.primitive (.number (.ofInt (compared rev p n)))) →
      compared rev p n = 0 → w = t →
      Answer j strict rev x z n r w t .compare (some p) (.zero name)
  | compared {p : Point} : Int.natAbs (compared rev p n) ≤ 1 → w = t →
      Answer j strict rev x z n r w t .compare (some p) .completes
  | equal {p : Point} : p.n = n → p.zone = z → w = t →
      Answer j strict rev x z n r w t .equal (some p) .equal
  | distance {p : Point} {k : TemporalZoneBag.Kind} {g : TemporalZoneBag.Goal} :
      (k = .since ∨ k = .until) → Measurement r k p n g w t →
      Answer j strict rev x z n r w t k (some p) g

def answer (j : ObjectId) (strict : Bool) (global : Object) (rev : Bool) (x : Text)
    (z : Zone) (n : Int) (r : Realm) (k : TemporalZoneBag.Kind) (b : Option Point)
    (goal : TemporalZoneBag.Goal) : TemporalWorld.Code S Unit :=
  match k,b,goal with
  | .create,none,.label name expected =>
    TemporalWorld.seq (binding strict global name (.object j))
      (ensure (decide (label z = expected.value x)))
  | .compare,some p,.zero name =>
    TemporalWorld.seq (binding strict global name (.primitive (.number (.ofInt (compared rev p n)))))
      (ensure (decide (compared rev p n = 0)))
  | .compare,some p,.completes => ensure (decide ((compared rev p n).natAbs ≤ 1))
  | .equal,some p,.equal => ensure (decide (p.n = n ∧ p.zone = z))
  | .since,some p,_ | .until,some p,_ => measure r k p n goal
  | _,_,_ => .blocked "unsupported zoned argument result"

theorem answer_iff :
    Runs sys (answer j strict global rev x z n r k b goal) w () t ↔
    Answer j strict rev x z n r w t k b goal := by
  unfold answer
  constructor
  · intro run
    split at run
    · rw [reads binding_iff,ensure_iff,decide_eq_true_eq] at run
      exact .label run.1 run.2.1 run.2.2
    · rw [reads binding_iff,ensure_iff,decide_eq_true_eq] at run
      exact .zero run.1 run.2.1 run.2.2
    · rw [ensure_iff,decide_eq_true_eq] at run
      exact .compared run.1 run.2
    · rw [ensure_iff,decide_eq_true_eq] at run
      exact .equal run.1.1 run.1.2 run.2
    · exact .distance (.inl rfl) (measure_iff.mp run)
    · exact .distance (.inr rfl) (measure_iff.mp run)
    · cases run
  · intro given
    cases given with
    | label bind same eq | zero bind same eq =>
      exact TemporalWorld.seq_iff.mpr ⟨_,binding_iff.mpr ⟨bind,rfl⟩,
        ensure_iff.mpr ⟨decide_eq_true same,eq⟩⟩
    | compared small eq => exact ensure_iff.mpr ⟨decide_eq_true small,eq⟩
    | equal one two eq => exact ensure_iff.mpr ⟨decide_eq_true ⟨one,two⟩,eq⟩
    | distance side result =>
      rcases side with rfl | rfl <;> exact measure_iff.mpr result

theorem returned (given : Answer j strict rev x z n r w t k b goal) :
    Returned j strict rev x z n r w t k b goal := by
  cases given with
  | label a b c => exact .label a b c
  | zero a b c => exact .zero a b c
  | compared a b => exact .compared a b
  | equal a b c => exact .equal a b c
  | distance side made => exact .distance side (measured made)

theorem returns_frame (given : Returned j strict rev x z n r w t k b goal) : w.extendsHeap t := by
  cases given with
  | label _ _ eq | zero _ _ eq | compared _ eq | equal _ _ eq => cases eq; exact World.unchanged _
  | distance _ made => exact measured_frame made

end JsProof.Test262.TemporalZoneBagComposition
