import Test262LegacyAccessors

/-!
Fresh Script globals mask inherited methods without modifying them.
Non-callable arguments and nullish receivers preserve the state left by
argument evaluation. Proxy descriptors supply only one accessor field.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

variable {h t : World} {x : String} {v : V} {a : Inputs} {c : Call}

theorem fresh_global (ok : reserve h x = some t) :
    binding x = true ∧ ∃ o, h.node globalId = some o ∧ o.extensible = true ∧
      o.own (key x) = none ∧ bindingValue t x = some .undef ∧
      ∀ id, id ≠ globalId → t.node id = h.node id := by
  rw [reserve] at ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,safe,ok⟩ := unpack ok
  cases ok
  have valid := guarded safe
  rw [Bool.and_eq_true,Bool.and_eq_true] at valid
  obtain ⟨⟨available,ext⟩,absent⟩ := valid
  refine ⟨available,o,node,ext,?_,?_,fun _ ne => Heap.node_setNode_other _ ne _⟩
  · cases own : o.own (key x) with
    | none => rfl
    | some => rw [own] at absent; cases absent
  · rw [bindingValue,Heap.node_setNode node]
    dsimp only [Bind.bind,Option.bind]
    rw [Object.own_put]
    rfl

theorem assigned (ok : assign h x v = some t) :
    bindingValue t x = some v ∧ t.extra.events = h.extra.events := by
  rw [assign] at ok
  obtain ⟨o,node,ok⟩ := unpack ok
  cases own : o.own (key x) with
  | none => rw [own] at ok; cases ok
  | some d =>
    rw [own] at ok
    cases d with
    | accessor => cases ok
    | data old w e cfg =>
      cases w <;> cases e <;> cases cfg <;> cases ok
      refine ⟨?_,rfl⟩
      rw [bindingValue,Heap.node_setNode node]
      dsimp only [Bind.bind,Option.bind]
      rw [Object.own_put]
      rfl

theorem nullish_receiver (given : c.Supplied h a) (bad : Lineage.Nullish a.receiver) :
    c.Executed h .typeError (a.log .typeError a.heap) :=
  ⟨a,a.heap,given,Legacy.run_iff.mp (Legacy.nullish bad),rfl⟩

theorem bad_argument {i : ObjectId} {side : Side} (given : c.Supplied h a)
    (method : a.method = .define side) (object : a.receiver = .object i)
    (bad : ∀ id, a.argument = .object id → callable a.heap id = false) :
    c.Executed h .typeError (a.log .typeError a.heap) := by
  refine ⟨a,a.heap,given,Legacy.run_iff.mp ?_,rfl⟩
  rw [method,object]
  exact Legacy.not_callable (i := i) rfl bad

theorem early_state {r : Objects.Completion V} (ran : c.Executed h r t)
    (rejected : c.Executed h .typeError (a.log .typeError a.heap)) :
    r = .typeError ∧ t.nodes = a.heap.nodes ∧
    t.extra.events = .action a.method a.receiver a.property a.argument .typeError ::
      a.heap.extra.events := by
  have eq := Option.some.inj ((call_iff.mpr ran).symm.trans (call_iff.mpr rejected))
  cases eq
  exact ⟨rfl,rfl,rfl⟩

theorem getter_descriptor (fn : ObjectId) :
    let d := fromDescriptor (Side.getter.fields fn)
    d.own (key "get") = some (.fresh (.object fn)) ∧ d.own (key "set") = none ∧
    d.own (key "enumerable") = some (.fresh (flag true)) ∧
    d.own (key "configurable") = some (.fresh (flag true)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem setter_descriptor (fn : ObjectId) :
    let d := fromDescriptor (Side.setter.fields fn)
    d.own (key "set") = some (.fresh (.object fn)) ∧ d.own (key "get") = none ∧
    d.own (key "enumerable") = some (.fresh (flag true)) ∧
    d.own (key "configurable") = some (.fresh (flag true)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem proxy_arguments {owner target hook : ObjectId} {k : Key}
    {d : Objects.Properties.Fields} (bodyIs : body h hook = some .thrower) :
    ∃ id after, defineTrap h hook owner target k d = some (.throwValue (.object id),after) ∧
      after.extra.events = .callback hook (.object owner)
        [.object target,keyValue k,.object h.nodes.length] :: h.extra.events ∧
      after.node h.nodes.length = some (fromDescriptor d) ∧ after.node id = some testError := by
  let u := (h.allocate (fromDescriptor d)).2
  let t := record u (.callback hook (.object owner)
    [.object target,keyValue k,.object h.nodes.length])
  refine ⟨t.nodes.length,(t.allocate testError).2,?_,rfl,?_,?_⟩
  · change invoke hook (.object owner) [.object target,keyValue k,.object h.nodes.length] u = _
    have b : body u hook = some .thrower := bodyIs
    rw [invoke,b]; rfl
  · exact Heap.allocate_preserves (h := t) (Heap.node_allocate h _) _
  · exact Heap.node_allocate t _
end JsProof.Test262.LegacyAccessors
