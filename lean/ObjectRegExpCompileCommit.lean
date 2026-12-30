import ObjectRegExpRecompileData

/-! Annex B.2.4.1 calls RegExpInitialize even when lastIndex is
non-writable. Once classification succeeds, denial of the final
Set preserves the full ordinary heap and leaves the new slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRecompile
open Values (Text)
open RegExpExec (lastKey)

variable {α S : Type} {r : Runtime α S} {m t : Memory α S} {o : Object}

theorem text_before_reset (slot : m.slots i = some old) (node : m.heap.node i = some o)
    (lock : o.own lastKey = some (.data v false false false))
    (pattern : m.read arg = none) (s₁ : input r m arg = some (.normal s,m))
    (s₂ : input r m flags = some (.normal f,m))
    (valid : r.classify s f = some (.valid code)) :
    Compiled r m (.object i) arg flags (.typeError,m.install i ⟨s,f,code⟩ m.heap) := by
  have brand : require m (.object i) = some i := by rw [require,slot]; rfl
  exact .branded brand (.convert pattern (.normal s₁ (.normal s₂
    (.valid valid ⟨_,_,denied_write r.call node lock,rfl⟩))))

theorem failed_commit (slot : m.slots i = some old) (node : m.heap.node i = some o)
    (lock : o.own lastKey = some (.data v false false false))
    (pattern : m.read arg = none) (s₁ : input r m arg = some (.normal s,m))
    (s₂ : input r m flags = some (.normal f,m))
    (valid : r.classify s f = some (.valid code))
    (ran : Compiled r m (.object i) arg flags out) :
    out.1 = .typeError ∧ out.2.heap = m.heap ∧ out.2.slots i = some ⟨s,f,code⟩ ∧
      ∀ j, j ≠ i → out.2.slots j = m.slots j := by
  have eq := deterministic ran (text_before_reset slot node lock pattern s₁ s₂ valid)
  rw [eq]
  exact ⟨rfl,rfl,here _ _ _ _,fun _ ne => other _ _ _ ne⟩

end JsProof.Objects.RegExpRecompile
