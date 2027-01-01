import FlowDeleteRules

/-!
After removing an arrow's own name or length the original closure remains
callable. An alias sees a missing own descriptor and the corresponding
read-only property of Function.prototype. This fact needs the ordinary
function chain. A derived class could inherit a different descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)

inductive InheritedMetadata : Key → Val → Prop where
  | name : InheritedMetadata (key "name") (text [])
  | length : InheritedMetadata (key "length") (num 0)

variable {sys : Machine} {m : Module} {s : World} {i : Nat} {o : Object}
  {k : Key} {d : Descriptor} {fn : Closure} {v : Val}

theorem InheritedMetadata.visible (known : InheritedMetadata k v) (m : Module) (i : Nat) :
    Act.omittedOwn m i k = false := by
  cases known <;> simp only [Act.omittedOwn,show Act.intrinsic (key "name") = false from rfl,
    show Act.intrinsic (key "length") = false from rfl,
    show Act.arrayIntrinsic (key "name") = false from rfl,
    show Act.arrayIntrinsic (key "length") = false from rfl,Bool.and_false,Bool.false_or]

theorem FunctionField.erased (hit : FunctionField m s.heap i o k d fn)
    (root : o.prototype = some 0) (known : InheritedMetadata k v) (cfg : d.configurable = true) :
    let t := {s with heap := s.heap.setNode i (o.erase k)}
    Runs sys (Act.deleteAt m i k) s (.ok (flag true)) t ∧
    closureAt t.heap i = some fn ∧
    Runs sys (Transfer.inspect m i (·.own k)) t (.ok none) t ∧
    Runs sys (Act.readAt m i k) t (.ok v) t ∧
    (∀ x, Runs sys (Act.writeAt m i k x) t (.error .typeError) t) := by
  let t := {s with heap := s.heap.setNode i (o.erase k)}
  have regular : Proxy.exotic t.heap i = false := hit.regular
  have vis : Module.opaqueFunction m t.heap i = false := hit.visible
  have code : closureAt t.heap i = some fn := hit.executable
  have node : t.heap.node i = some (o.erase k) := Objects.Heap.node_setNode hit.node _
  have hidden : Act.hiddenFunctionKey t.heap i k = true := by
    rw [Act.hiddenFunctionKey.eq_def,node,Option.bind_some,o.own_erase]
    cases known <;> rfl
  have compact : Act.compact t.heap i = true := by
    rw [Act.compact,node]
    change (o.prototype == some 0) = true
    rw [root]
    rfl
  refine ⟨hit.delete (known.visible _ _) cfg,code,?_,?_,?_⟩
  · rw [Transfer.inspect,Runs.read_iff,regular,vis,node]
    simp only [o.own_erase]
    exact .done
  · rw [Act.readAt,Runs.read_iff,regular,Bool.false_and,ite_eq_right (by decide : ¬ false = true),Module.callableIn,hit.dynamic,code]
    simp only [Option.map_some,Option.orElse,hit.named]
    rw [hidden,Act.readExtra,Act.extraProperty,compact]
    cases known <;> exact .done
  · intro x
    rw [Act.writeAt,Runs.read_iff,regular,ite_eq_right (by decide : ¬ false = true),vis,Module.callableIn,hit.dynamic,code]
    rw [Option.map_some,Option.orElse]
    dsimp only
    rw [hidden, Bool.or_true]
    rw [Act.writeExtra,Act.extraProperty,compact]
    cases known <;> exact .done

end JsProof.Flow
