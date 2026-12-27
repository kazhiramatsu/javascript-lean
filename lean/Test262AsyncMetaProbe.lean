import Test262AsyncMetaRealm

/-!
The pinned property helper tests the descriptor, probes assignment
and restores a changed data value, then attempts deletion. Project the
actual post-state, including the deliberate absence of a configurable
member after a successful final probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open Objects
open GeneratorMeta (World V Probe Store unpack guarded writeCheck deleteCheck)

structure DataTrial (s t : World) (target : ObjectId) (k : Key)
    (old : V) (w c : Bool) (ready : Store) : Prop where
  original : ∃ o, s.heap.node target = some o ∧ o.own k = some (.data old w false c)
  hidden : ¬ Properties.Enumerates s.heap target k
  assignment : writeCheck s.heap target k old w = some ready
  deleted : ∃ flag o, Properties.delete ready target k = some (.normal flag,t.heap) ∧
    t.heap.node target = some o ∧ (o.own k).isNone = c

theorem checked {s t : World} {i k v w e c desc}
    (ok : Probe.run s i k (.descriptor v w e c) = some (desc,t)) :
    s.helpers = .property ∧ e = false ∧
    ∃ old ready, desc = .data old w false c ∧
      (∀ d, v = some d → old = .primitive d) ∧ DataTrial s t i k old w c ready := by
  rw [Probe.run] at ok
  obtain ⟨_,helper,ok⟩ := unpack ok
  have selected : s.helpers = .property := by
    have h := guarded helper
    cases hs : s.helpers <;> rw [hs] at h <;> first | rfl | cases h
  have body : (do
      let o ← s.heap.node i
      let .data old a false b ← o.own k | none
      guard (Probe.agrees old a b (.descriptor v w e c))
      let ready ← writeCheck s.heap i k old a
      let final ← deleteCheck ready i k b
      pure (Descriptor.data old a false b,{s with heap := final})) = some (desc,t) := by
    cases hr : s.role i <;> rw [hr] at ok <;> first | exact ok | cases ok
  obtain ⟨o,node,ok⟩ := unpack body
  obtain ⟨item,own,ok⟩ := unpack ok
  cases item with
  | accessor => cases ok
  | data old a visible b =>
    cases visible with
    | true => cases ok
    | false =>
      obtain ⟨_,agrees,trials⟩ := unpack ok
      have h := guarded agrees
      change (decide (a = w ∧ e = false ∧ b = c) &&
        (match (generalizing := false) v with | some d => Properties.same old (.primitive d) | none => true)) = true at h
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,rfl⟩,expected⟩ := h
      obtain ⟨ready,written,rest⟩ := unpack trials
      obtain ⟨final,deleted,finished⟩ := unpack rest
      cases finished
      refine ⟨selected,rfl,old,ready,rfl,?_,
        ⟨⟨o,node,own⟩,GeneratorMeta.hidden_own node own,written,
          GeneratorMeta.deleteChecked (h := ready) deleted⟩⟩
      intro d h
      subst v
      exact (Properties.same_iff _ _).mp expected

end JsProof.Test262.AsyncMeta
