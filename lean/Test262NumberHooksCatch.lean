import Test262NumberHooksEffects

/-!
A normal Number result is compared with SameValue. Two object results throw a fresh same-realm TypeError. An additional Number call in the diagnostic expression can run only on normal completion of the first call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects

def Returns (m : Methods) (n : Number) :=
  ∃ t, Coerced .left m (initial m {}) (.normal n,t)

def returns (m : Methods) (n : Number) :=
  match attempt .left m (initial m {}) with
  | some (.normal value,_) => value.sameValue n
  | _ => false

theorem returns_iff : returns m n = true ↔ Returns m n := by
  rw [returns]
  constructor
  · intro ok
    cases result : attempt .left m (initial m {}) with
    | none => rw [result] at ok; cases ok
    | some out =>
      obtain ⟨c,t⟩ := out
      rw [result] at ok
      cases c with
      | normal x =>
        have eq : x = n := of_decide_eq_true ok
        exact ⟨t,eq ▸ attempt_iff.mp result⟩
      | _ => cases ok
  · rintro ⟨t,hit⟩
    rw [attempt_iff.mpr hit]
    exact decide_eq_true rfl

theorem Returns.effects (hit : Returns m n) :
    ∃ t, Coerced .left m (initial m {}) (.normal n,t) ∧
      t.extra = order .left m ∧ t.nodes.length = (initial m {}).nodes.length + allocated m := by
  obtain ⟨t,one⟩ := hit
  exact ⟨t,one,one.effects⟩

def denied (m : Methods) := decide (m.value = some .fresh ∧ m.text = some .fresh)

def Native (h : Memory) :=
  ∃ i t, h.allocate nativeError = (i,t) ∧ h.node i = none ∧
    t.node i = some nativeError ∧
    Get inert t 6 prototypeKey (.object 6) 1 (.normal (.object 5),t) ∧
    Lineage.contains t i 5 = some true

def Denied (m : Methods) :=
  m.value = some .fresh ∧ m.text = some .fresh ∧
  ∃ h, Coerced .left m (initial m {}) (.typeError,h) ∧ Native h

theorem denied_iff : denied m = true ↔ Denied m := by
  rw [denied,decide_eq_true_eq]
  constructor
  · obtain ⟨v,t,i,b⟩ := m
    rintro ⟨(rfl : v = _),(rfl : t = _)⟩
    refine ⟨rfl,rfl,?_⟩
    cases b <;> cases i <;>
      exact ⟨_,attempt_iff.mp rfl,_,_,rfl,rfl,rfl,get_iff.mpr rfl,rfl⟩
  · exact fun q => ⟨q.1,q.2.1⟩

def calls (retry : Memory → List Memory) (m : Methods) :=
  let h := initial m {}
  match attempt .left m h with
  | some (.normal _,t) => h :: retry t
  | some _ => [h]
  | none => []

theorem Denied.once (ok : Denied m) (retry : Memory → List Memory) :
    calls retry m = [initial m {}] ∧
    ∃ h, Coerced .left m (initial m {}) (.typeError,h) ∧
      h.extra = [⟨.left,.value⟩,⟨.left,.string⟩] ∧ h.nodes.length = 18 ∧ Native h := by
  obtain ⟨a,b,h,hit,test⟩ := ok
  obtain ⟨log,len⟩ := hit.effects
  change h.extra = _ at log
  change h.nodes.length = _ at len
  rw [order,a,b] at log
  rw [allocated,a,b] at len
  rw [calls]
  dsimp only
  rw [attempt_iff.mpr hit]
  exact ⟨rfl,h,hit,log,len,test⟩

end JsProof.Test262.NumberHooks
