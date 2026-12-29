import ObjectReflectOrdinary
import ObjectIntegrityProxy

/-! Reflect.preventExtensions returns the internal method's Boolean
unchanged. For an affirmative Proxy trap the invariant is checked
against the post-call target. A refusal keeps all prior effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection.Prevent
variable {S : Type}

def dispatch (hooks : Integrity.Proxy.Hooks S) (h : Heap S) (i : ObjectId) :
    Action → Option (Outcome S Value)
  | .prevent => boolResult (Integrity.Proxy.prevent hooks h i)
  | _ => none

def ops (base : Ops S) (hooks : Integrity.Proxy.Hooks S) : Ops S :=
  {base with dispatch := dispatch hooks}

variable {hooks : Integrity.Proxy.Hooks S} {base : Ops S} {h t u : Heap S}
  {i target handler f : ObjectId} {o : Object}

theorem ordinary (plain : hooks.base.link h i = .ordinary) (found : h.node i = some o) :
    Executes (ops base hooks) h .prevent (.object i) []
      (.normal (Trap.flag true),h.setNode i (Integrity.close o)) := by
  apply run_iff.mp
  change boolResult (Integrity.Proxy.prevent hooks h i) = _
  rw [Integrity.Proxy.prevent,Proxies.dispatch,plain]
  dsimp only [Integrity.ordinary]
  rw [found]
  rfl

theorem refused (live : hooks.base.link h i = .live target handler)
    (plain : hooks.base.link h target = .ordinary)
    (lookup : hooks.base.lookup h handler .preventExtensions = (.normal (some f),t))
    (reply : hooks.prevent t f handler target = (.normal false,u)) :
    Executes (ops base hooks) h .prevent (.object i) [] (.normal (Trap.flag false),u) := by
  apply run_iff.mp
  change boolResult (Integrity.Proxy.prevent hooks h i) = _
  rw [Integrity.Proxy.prevent,Proxies.trapped_after_lookup live plain lookup,reply]
  rfl

theorem affirmed (live : hooks.base.link h i = .live target handler)
    (plain : hooks.base.link h target = .ordinary)
    (lookup : hooks.base.lookup h handler .preventExtensions = (.normal (some f),t))
    (reply : hooks.prevent t f handler target = (.normal true,u))
    (hit : u.node target = some o) :
    Executes (ops base hooks) h .prevent (.object i) []
      (if o.extensible then (.typeError,u) else (.normal (Trap.flag true),u)) := by
  apply run_iff.mp
  change boolResult (Integrity.Proxy.prevent hooks h i) = _
  rw [Integrity.Proxy.prevented live plain lookup reply hit]
  cases o.extensible <;> rfl

end JsProof.Objects.Reflection.Prevent
