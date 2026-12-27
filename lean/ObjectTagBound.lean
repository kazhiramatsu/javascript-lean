import ObjectTagEffects

/-!
A local exactness statement requires enough inspection fuel only for
the receiver in this call. A successful run supplies the witness itself.
Run failure gives no negative assertion about JavaScript.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Tagging
open Values

variable {S : Type} {ops : Operations S} {h : Heap S} {v : Value} {out : Outcome S Value}

def Sufficient (ops : Operations S) (h : Heap S) (v : Value) : Prop :=
  ∀ i t, Lineage.coerce ops.realm h v = some (.normal i,t) →
    ∃ answer, Arrays.classify ops.brands t (.object i) t.nodes.length = some answer

theorem enough (ok : run ops h v = some out) : Sufficient ops h v := by
  intro i t boxed
  rw [coerced boxed,finish] at ok
  cases found : Arrays.classify ops.brands t (.object i) t.nodes.length with
  | some x => exact ⟨x,rfl⟩
  | none => rw [found] at ok; cases ok

theorem replay (budget : Sufficient ops h v) (derivation : Describes ops h v out) :
    run ops h v = some out := by
  cases derivation with
  | undef | null => rfl
  | revoked coerce classified =>
    obtain ⟨_,found⟩ := budget _ _ coerce
    cases (Arrays.classify_sound found).deterministic classified
    rw [coerced coerce,finish,found]
  | read coerce classified read =>
    obtain ⟨_,found⟩ := budget _ _ coerce
    cases (Arrays.classify_sound found).deterministic classified
    rw [coerced coerce,finish,found,read]
    rfl

theorem checked_iff : run ops h v = some out ↔ Sufficient ops h v ∧ Describes ops h v out :=
  ⟨fun ok => ⟨enough ok,sound ok⟩,fun r => replay r.1 r.2⟩

end JsProof.Objects.Tagging
