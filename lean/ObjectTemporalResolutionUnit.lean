import ObjectTemporalResolutionBreakdown

/-!
An alias preserves the full computation, including rejection. The
helper still needs evidence of normal completion. Certify the singular
call once and use substitution for the plural call, including storage
of every rounded duration component.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Resolution
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

def singular (u : Measure) : Text := Options.ascii u.name
def plural (u : Measure) : Text := singular u ++ [115]

theorem names (u : Measure) :
    Options.unitName (singular u) = some u ∧ Options.unitName (plural u) = some u := by
  cases u <;> exact ⟨rfl,rfl⟩

def compute (since : Bool) (side : Side) (x : Text) (a b : Payload) : Option Duration := do
  guard (decide (a.family = b.family))
  let g ← UnitOrder.group a.family
  let u ← UnitOrder.accepted g x
  let d ← raw since a b (format a.family u side)
  save d

structure Difference (since : Bool) (side : Side) (x : Text) (a b : Payload)
    (result : Duration) : Prop where
  same : a.family = b.family
  steps : ∃ g u d, Options.readOrder .difference a.family = some (Options.diff g) ∧
    Options.unitName x = some u ∧ g.contains u = true ∧
    Decomposed since a b (format a.family u side) d ∧ Saved d result
  valid : result.valid = true

theorem computed {since side x a b d} (h : compute since side x a b = some d) :
    Difference since side x a b d := by
  unfold compute at h
  obtain ⟨_,eq,h⟩ := Exact.next h
  obtain ⟨g,group,h⟩ := Exact.next h
  obtain ⟨unit,accepted,h⟩ := Exact.next h
  obtain ⟨value,balance,h⟩ := Exact.next h
  obtain ⟨name,belongs⟩ := UnitOrder.recognized accepted
  exact ⟨of_decide_eq_true (guard_true eq),⟨g,unit,value,UnitOrder.order group,
    name,belongs,decomposed balance,saved h⟩,(saved h).output⟩

theorem alias (since : Bool) (side : Side) (x y : Text) (a b : Payload)
    (h : Options.unitName x = Options.unitName y) :
    compute since side x a b = compute since side y a b := by
  unfold compute UnitOrder.accepted
  rw [h]

theorem equivalent (since : Bool) (side : Side) (u : Measure) (a b : Payload) :
    compute since side (plural u) a b = compute since side (singular u) a b :=
  alias _ _ _ _ _ _ ((names u).2.trans (names u).1.symm)

def run (since : Bool) (side : Side) (x : Text) (a b : Payload) : Option Duration := do
  let u ← Options.unitName x
  guard (decide (x = singular u))
  compute since side x a b

structure Agreement (since : Bool) (side : Side) (x : Text) (a b : Payload)
    (d : Duration) : Prop where
  unit : ∃ u, x = singular u
  singularValue : Difference since side x a b d
  pluralValue : Difference since side (x ++ [115]) a b d

theorem agreement {since side x a b d} (ok : run since side x a b = some d) :
    Agreement since side x a b d := by
  unfold run at ok
  obtain ⟨u,_,ok⟩ := Exact.next ok
  obtain ⟨_,eq,ok⟩ := Exact.next ok
  have use := of_decide_eq_true (guard_true eq)
  subst x
  exact ⟨⟨u,rfl⟩,computed ok,computed ((equivalent since side u a b).trans ok)⟩

end JsProof.Objects.Temporal.Resolution
