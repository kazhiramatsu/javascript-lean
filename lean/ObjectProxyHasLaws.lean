import ObjectProxyHas

/-!
The has invariant uses the target after the trap. A revoked Proxy
never calls a handler. Truthy results need no target snapshot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Proxies.Presence
open Values

variable {S : Type} {hooks : Hooks S} {h t u : Heap S} {i target handler trap : ObjectId}
  {key : Key} {v : Value} {o : Object} {old : Descriptor}

theorem revoked (dead : hooks.link h i = .revoked) :
    run hooks h i key = some (.typeError,h) := by rw [run,dead]

theorem forwarding (proxy : hooks.link h i = .live target handler)
    (ordinary : hooks.link h target = .ordinary)
    (missing : hooks.method h handler = some (.normal none,t)) :
    run hooks h i key = direct t target key := by
  rw [run,proxy]
  dsimp only
  rw [ite_eq_left ordinary,Outcome.after,missing];rfl

theorem called (proxy : hooks.link h i = .live target handler)
    (ordinary : hooks.link h target = .ordinary)
    (lookup : hooks.method h handler = some (.normal (some trap),t))
    (invoked : hooks.call t trap (.object handler) [.object target,keyValue key] =
      some (.normal v,u)) :
    run hooks h i key = settle target key v u := by
  rw [run,proxy]
  dsimp only
  rw [ite_eq_left ordinary,Outcome.after,lookup]
  change Outcome.after (hooks.call t trap (.object handler) [.object target,keyValue key])
    (settle target key) = _
  rw [Outcome.after,invoked];rfl

theorem yes (hit : Properties.truthy v = true) :
    settle target key v h = some (.normal true,h) := settle_iff.mpr (.yes hit)

theorem hide (no : Properties.truthy v = false)
    (after : u.node target = some o) (own : o.own key = some old) :
    settle target key v u = some (.normal false,u) ↔
      old.configurable = true ∧ o.extensible = true := by
  rw [← hide_iff own,settle_iff]
  constructor
  · intro ok
    cases ok with
    | no _ hit valid => rw [after] at hit;cases hit;exact valid
  · intro valid
    exact .no no after valid

theorem violated (no : Properties.truthy v = false)
    (after : u.node target = some o) (own : o.own key = some old)
    (forbidden : old.configurable = false ∨ o.extensible = false) :
    settle target key v u = some (.typeError,u) := by
  apply settle_iff.mpr
  refine .invalid no after (Bool.eq_false_iff.mpr ?_)
  intro valid
  obtain ⟨config,open_⟩ := (hide_iff own).mp valid
  rcases forbidden with closed | closed
  · rw [closed] at config;cases config
  · rw [closed] at open_;cases open_

theorem after_trap (proxy : hooks.link h i = .live target handler)
    (ordinary : hooks.link h target = .ordinary)
    (lookup : hooks.method h handler = some (.normal (some trap),t))
    (invoked : hooks.call t trap (.object handler) [.object target,keyValue key] =
      some (.normal v,u))
    (no : Properties.truthy v = false) (after : u.node target = some o)
    (own : o.own key = some old)
    (forbidden : old.configurable = false ∨ o.extensible = false) :
    run hooks h i key = some (.typeError,u) :=
  (called proxy ordinary lookup invoked).trans (violated no after own forbidden)

end JsProof.Objects.Proxies.Presence
