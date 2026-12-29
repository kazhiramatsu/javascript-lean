import ObjectOwnDescriptorsOrder
import ObjectIntegrityProxy

/-! A missing defineProperty trap forwards the *partial* descriptor.
On redefinition, the target retains its exact key sequence even when
the descriptor kind changes. Lookup effects precede this guarantee. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Proxies.Redefined
open Properties
variable {S : Type} {h t u : Heap S} {i target handler : ObjectId} {fields : Fields} {k : Key}

def Applied (h : Heap S) (i : ObjectId) (k : Key) (fields : Fields) (t : Heap S) : Prop :=
  ∃ o b, h.node i = some o ∧ Properties.Applied o k fields b ∧ t = h.setNode i b ∧
    t.node i = some b ∧ (∀ d, o.own k = some d → b.ownKeys = o.ownKeys)

theorem applied (ok : Integrity.ordinary.define h i k fields = some (.normal true,t)) :
    Applied h i k fields t := by
  change (do
    let o ← h.node i
    match Properties.define o k fields with
    | none => return (.normal false,h)
    | some b => return (.normal true,h.setNode i b)) = some (Objects.Completion.normal true,t) at ok
  cases node : h.node i with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    cases update : Properties.define o k fields with
    | none => simp only [Option.bind_eq_bind,Option.bind_some,update] at ok; cases ok
    | some b =>
      simp only [Option.bind_eq_bind,Option.bind_some,update] at ok
      cases ok
      have allowed := Properties.define_iff.mp update
      exact ⟨o,b,node,allowed,rfl,Heap.node_setNode node b,
        fun _ hit => OwnDescriptors.existing hit allowed⟩

theorem forwarded_define {hooks : Integrity.Proxy.Hooks S}
    (proxy : hooks.base.link h i = .live target handler)
    (base : hooks.base.link h target = .ordinary)
    (absent : hooks.base.lookup h handler .define = (.normal none,u))
    (ok : Integrity.Proxy.define hooks h i k fields = some (.normal true,t)) :
    Applied u target k fields t := by
  unfold Integrity.Proxy.define at ok
  rw [forwarded proxy base absent] at ok
  exact applied ok

end JsProof.Objects.Proxies.Redefined
