import Test262JSONBigInt

/-! One explicitly parsed host realm. Both modes call the original
local JSON.stringify. A foreign wrapper continues to inherit the
foreign BigInt prototype after the local prototype is changed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigIntRealm
open Objects
open JSONBigInt (initial slot install box proto hookKey)

abbrev Program := JSONBigInt.Program
abbrev lexAll := JSONBigInt.lexAll
abbrev parse := JSONBigInt.parseForeign
abbrev check := JSONBigInt.check
abbrev Verified := JSONBigInt.Verified

theorem verified {p} (ok : check p = true) : Verified p := JSONBigInt.verified ok

theorem foreign_proto (z : Int) :
    let (i,t) := box .foreign initial z
    t.node i = some (Reviver.fresh (proto .foreign)) ∧
    proto .current ≠ proto .foreign ∧
    slot t i = some ⟨i,.foreign,z⟩ :=
  ⟨(JSONBigInt.boxed initial .foreign z).2.1,by decide,
    (JSONBigInt.boxed initial .foreign z).2.2.1⟩

theorem unaffected (z : Int) :
    let (i,t) := box .foreign initial z
    ∃ u, install t .current .display = some u ∧
      ∀ call : Calls JSONBigInt.Info,
        Get call u i hookKey (.object i) 3 (.normal .undef,u) := by
  refine ⟨_,rfl,?_⟩
  intro call
  exact Objects.get_iff.mpr rfl

theorem inherited (z : Int) :
    let (i,t) := box .foreign initial z
    ∃ u fn, install t .foreign .display = some u ∧ JSONBigInt.lookup u fn = some .display ∧
      ∀ call : Calls JSONBigInt.Info,
        Get call u i hookKey (.object i) 3 (.normal (.object fn),u) := by
  refine ⟨_,(box .foreign initial z).2.nodes.length,rfl,rfl,?_⟩
  intro call
  exact Objects.get_iff.mpr rfl

end JsProof.Test262.JSONBigIntRealm
