import ObjectProxyDelete

/-!
The original handler and target survive method lookup. Abrupt trap
completion bypasses descriptor checks. Invariants use post-call state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Proxies.Removal
open Values

open Presence (keyValue)
variable {S : Type} {hooks : Presence.Hooks S} {h t u : Heap S} {i target handler trap : ObjectId}
  {k : Key} {e v : Value} {o : Object} {d : Descriptor}

theorem revoked (dead : hooks.link h i = .revoked) :
    run hooks h i k = some (.typeError,h) := by rw [run,dead]

theorem forwarding (proxy : hooks.link h i = .live target handler)
    (base : hooks.link h target = .ordinary)
    (missing : hooks.method h handler = some (.normal none,t)) :
    run hooks h i k = Deletion.remove t target k := by
  rw [run,proxy]
  dsimp only
  rw [ite_eq_left base,Outcome.after,missing]
  rfl

theorem trapped (proxy : hooks.link h i = .live target handler)
    (base : hooks.link h target = .ordinary)
    (lookup : hooks.method h handler = some (.normal (some trap),t)) :
    run hooks h i k =
      Outcome.after (hooks.call t trap (.object handler) [.object target,keyValue k])
        (finish target k) := by
  rw [run,proxy]
  dsimp only
  rw [ite_eq_left base,Outcome.after,lookup]
  rfl

theorem abrupt (proxy : hooks.link h i = .live target handler)
    (base : hooks.link h target = .ordinary)
    (lookup : hooks.method h handler = some (.normal (some trap),t))
    (called : hooks.call t trap (.object handler) [.object target,keyValue k] =
      some (.throwValue e,u)) : run hooks h i k = some (.throwValue e,u) :=
  (trapped proxy base lookup).trans (Outcome.abort called _)

theorem normal (proxy : hooks.link h i = .live target handler)
    (base : hooks.link h target = .ordinary)
    (lookup : hooks.method h handler = some (.normal (some trap),t))
    (called : hooks.call t trap (.object handler) [.object target,keyValue k] =
      some (.normal v,u)) : run hooks h i k = finish target k v u := by
  rw [trapped proxy base lookup,Outcome.after,called];rfl

theorem declined (no : Properties.truthy v = false) :
    finish target k v u = some (.normal false,u) := finish_iff.mpr (.falseResult no)

theorem absent (yes : Properties.truthy v = true)
    (after : u.node target = some o) (empty : o.own k = none) :
    finish target k v u = some (.normal true,u) := by
  apply finish_iff.mpr
  exact .accepted yes after (by unfold honorsOwn;rw [empty])

theorem retained (yes : Properties.truthy v = true)
    (after : u.node target = some o) (entry : o.own k = some d) :
    finish target k v u = some (.normal true,u) ↔
      d.configurable = true ∧ o.extensible = true := by
  constructor
  · intro ok
    have proof := finish_iff.mp ok
    cases proof with
    | accepted _ found checks =>
      cases Option.some.inj (found.symm.trans after)
      exact (hide_iff entry).mp checks
  · intro flags
    exact finish_iff.mpr (.accepted yes after ((hide_iff entry).mpr flags))

theorem invariant (yes : Properties.truthy v = true)
    (after : u.node target = some o) (entry : o.own k = some d)
    (blocked : d.configurable = false ∨ o.extensible = false) :
    finish target k v u = some (.typeError,u) := by
  apply finish_iff.mpr
  refine .rejected yes after (Bool.eq_false_iff.mpr ?_)
  intro valid
  obtain ⟨config,canGrow⟩ := (hide_iff entry).mp valid
  rcases blocked with no|no
  · cases config.symm.trans no
  · cases canGrow.symm.trans no

end JsProof.Objects.Proxies.Removal
