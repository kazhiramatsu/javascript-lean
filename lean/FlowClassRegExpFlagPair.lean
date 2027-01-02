import FlowClassRegExpFlagProbes
import FlowClassOrdinaryGet
import Test262RegexpFlagRealm

/-! The two realms share a heap but not the identity of their intrinsics.
    Each snapshot allocates a descriptor in the calling realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagRealm.PairFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open RegexpFlagProperty.FlagFlow (Code equal equal_iff)
open PrimitiveHome (key)
open Flow.Linear (fetch Confirms expectTrue)

def acquire (p : Pair) (r : Side) : Code Unit :=
  (equal (address r .global) (key "RegExp") (.object (address r .regexp))).bind fun _ =>
  (equal (address r .regexp) (key "prototype") (.object (address r .proto))).bind fun _ =>
  (closed (IntrinsicPlans.snapshot (address r .proto) (address .here .base)
    (p.atSide r).key)).bind fun j =>
  equal j Part.getter.key (.object (address r .getter))

theorem acquired {p r h t} (yes : Captured p r h t) :
    Flow.Runs machine (acquire p r) h () t := by
  obtain ⟨j,seen,_,getter⟩ := yes.snapshot
  apply Flow.Runs.bind (equal_iff.mpr ⟨yes.global,rfl⟩)
  apply Flow.Runs.bind (equal_iff.mpr ⟨yes.proto,rfl⟩)
  apply Flow.Runs.bind (a := j) (u := t)
  · rw [closed_iff (sys := IntrinsicPlans.system),IntrinsicPlans.snapshot_iff]
    exact seen
  exact equal_iff.mpr ⟨getter,rfl⟩

theorem acquire_iff {p r h t} (std : Standard p h) :
    Flow.Runs machine (acquire p r) h () t ↔ Captured p r h t := by
  refine ⟨fun ran => ?_,acquired⟩
  obtain ⟨u,yes⟩ := capture std r
  have eq := (Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp (acquired yes))
  cases eq
  exact yes

def prime (p : Pair) : Code Unit := (acquire p .here).bind fun _ => acquire p .there

theorem prime_iff {p h} :
    Flow.Runs machine (prime p) (initial p) () h ↔ Ready p h := by
  rw [prime,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,a,b⟩
    have first := (acquire_iff (standard p)).mp a
    exact ⟨distinct,u,first,(acquire_iff first.retained).mp b⟩
  rintro ⟨_,u,a,b⟩
  exact ⟨_,u,acquired a,acquired b⟩

end JsProof.Test262.RegexpFlagRealm.PairFlow
