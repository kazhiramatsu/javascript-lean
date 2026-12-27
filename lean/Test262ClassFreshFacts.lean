import Test262ClassFresh

/-!
Separation consequences. Re-evaluating a class at the same syntactic
site changes the owner of every private name declared there. A write to
a field preserves slots on other receivers and in other scopes. These
statements use the operations of the Script interpreter directly.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

theorem current_owner {w parent outer self shape info final}
    (made : evaluate w parent outer self shape = some (info,final))
    {a ctx receiver args r} (access : Prepared a ctx receiver args r)
    (environment : ctx.env = info.env)
    (localName : PrivateScope.declares (names shape.items) a.label = true) :
    r.address.owner = info.cls.ctor := by
  obtain ⟨b,found,owner,_⟩ := access
  have scope := (lexical (evaluated made).1).2.2.1
  have resolved := PrivateScope.resolves_iff.mpr found
  rw [environment,scope,PrivateScope.resolve] at resolved
  change (if PrivateScope.declares (names shape.items) a.label then some _
    else _) = some b at resolved
  rw [localName] at resolved
  cases resolved
  exact owner

theorem owner_separation {w parent outer self shape first after second before final}
    (one : evaluate w parent outer self shape = some (first,after))
    (two : evaluate before parent outer self shape = some (second,final))
    (growth : after.heap.nodes.length ≤ before.heap.nodes.length)
    {a c₁ c₂ base₁ base₂ args₁ args₂ r₁ r₂}
    (firstAccess : Prepared a c₁ base₁ args₁ r₁)
    (secondAccess : Prepared a c₂ base₂ args₂ r₂)
    (env₁ : c₁.env = first.env) (env₂ : c₂.env = second.env)
    (declared : PrivateScope.declares (names shape.items) a.label = true) :
    r₁.address.owner < r₂.address.owner ∧ r₁.address ≠ r₂.address := by
  have order : r₁.address.owner < r₂.address.owner := by
    rw [current_owner one firstAccess env₁ declared,
        current_owner two secondAccess env₂ declared,(lexical (evaluated two).1).1]
    exact Nat.lt_of_lt_of_le (evaluated one).2 growth
  exact ⟨order,fun h => Nat.ne_of_lt order (congrArg Address.owner h)⟩

theorem no_reuse {w : World} {fn id next old obj}
    (made : w.method fn = some (id,next)) (prior : w.heap.node old = some obj) :
    id ≠ old := by
  intro eq
  have free := (new_method made).2.1
  rw [eq,prior] at free
  cases free

theorem first_receiver {w info receiver next} (ok : Created w info receiver next) :
    receiver = w.heap.nodes.length ∧ w.heap.node receiver = none := by
  obtain ⟨id,_⟩ := ok
  rw [id]
  exact ⟨rfl,w.heap.allocate_fresh _⟩

theorem factory_bound_twice {f : Factory} {w v₁ v₂ between final name}
    (classes : f.instantiate = false)
    (first : f.invoke w = some (v₁,between))
    (second : f.invoke (between.bind name v₁) = some (v₂,final)) : v₁ ≠ v₂ := by
  obtain ⟨a,made,rfl⟩ := factory_class classes first
  obtain ⟨b,made',rfl⟩ := factory_class classes second
  have order : a.cls.ctor < b.cls.ctor := by
    rw [(lexical (evaluated made').1).1]
    exact (evaluated made).2
  exact fun eq => Nat.ne_of_lt order (Objects.Value.object.inj eq)

theorem field_write {fs h a old v} (prior : findSlot h a = some (.field old)) :
    Request.execute ⟨a,.write v⟩ fs h =
      some (.normal (.primitive v),putSlot h a (.field v)) := by
  change asValue (privateWrite (applyFn fs) h a v) = _
  rw [privateWrite,prior]
  rfl

theorem unaffected {fs h a old v next}
    (prior : findSlot h a = some (.field old))
    (ran : Request.execute ⟨a,.write v⟩ fs h = some next) :
    findSlot next.2 a = some (.field v) ∧
    ∀ b, b ≠ a → findSlot next.2 b = findSlot h b := by
  rw [field_write prior] at ran
  cases ran
  exact ⟨find_put _ _ _,fun _ different => find_other _ different _⟩
end JsProof.Test262.Classes.Fresh
