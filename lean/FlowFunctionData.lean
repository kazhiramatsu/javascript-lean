import FlowClosure
import FlowDefineRules

/-!
An arrow's internal call target and its own metadata have separate
lifetimes. Reading a descriptor observes the current heap. Changing that
descriptor preserves the original executable and captured locations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
open Objects (Object Descriptor Search)

structure FunctionField (m : Module) (h : Heap) (i : Nat) (o : Object) (k : Key)
    (d : Descriptor) (fn : Closure) : Prop where
  dynamic : Module.callableAt m i = none
  executable : closureAt h i = some fn
  named : fn.name.isSome = true
  node : h.node i = some o
  field : o.own k = some d
  regular : Proxy.exotic h i = false

variable {m : Module} {s t : World} {h : Heap} {sys : Machine}
  {i : Nat} {o : Object} {k : Key} {d : Descriptor} {fn : Closure}
  {v x : Val} {e c : Bool} {out : Reply}

theorem Closure.node (s : World) (params body hint) :
    (allocate s params body hint).heap.node s.heap.nodes.length = some (surface params hint) :=
  s.heap.node_allocate _

theorem Closure.own_name (params body units)
    (fresh : Module.callableAt m s.heap.nodes.length = none)
    (regular : Proxy.exotic s.heap s.heap.nodes.length = false) :
    FunctionField m (allocate s params body (some units)).heap s.heap.nodes.length
      (surface params (some units)) (key "name") (.data (text units) false false true)
      (save s params body (some units)) :=
  ⟨fresh,saved _ _ _ _,rfl,node _ _ _ _,rfl,regular⟩

theorem Closure.own_length (params body units)
    (fresh : Module.callableAt m s.heap.nodes.length = none)
    (regular : Proxy.exotic s.heap s.heap.nodes.length = false) :
    FunctionField m (allocate s params body (some units)).heap s.heap.nodes.length
      (surface params (some units)) (key "length") (.data (num params.length) false false true)
      (save s params body (some units)) :=
  ⟨fresh,saved _ _ _ _,rfl,node _ _ _ _,rfl,regular⟩

namespace FunctionField

theorem visible (hit : FunctionField m h i o k d fn) :
    Module.opaqueFunction m h i = false := by
  rw [Module.opaqueFunction,Module.callableIn,hit.dynamic,hit.executable]
  cases eq : fn.name with
  | none => have yes := hit.named; rw [eq] at yes; cases yes
  | some => simp only [Option.map_some,eq]; rfl

theorem accessible (hit : FunctionField m h i o k d fn) :
    Act.hiddenFunctionKey h i k = false := by
  rw [Act.hiddenFunctionKey.eq_def,hit.node,Option.bind_some,hit.field]
  rfl

theorem lookup (hit : FunctionField m h i o k d fn) :
    Search h i k h.nodes.length (some ⟨i,d⟩) := by
  have lt := Objects.Heap.node_lt hit.node
  cases len : h.nodes.length with
  | zero => rw [len] at lt; exact False.elim (Nat.not_lt_zero i lt)
  | succ _ => exact .own hit.node hit.field

theorem path (hit : FunctionField m h i o k d fn) : Proxy.barrier h i k = none :=
  Proxy.own_path hit.regular hit.node hit.field

theorem observe (hit : FunctionField m s.heap i o k d fn)
    (read : Runs sys (Act.readOwn i d) s out t) :
    Runs sys (Act.readAt m i k) s out t := by
  rw [Act.readAt,Runs.read_iff,Proxy.simple_read hit.path,hit.lookup.run,Module.callableIn,hit.dynamic,hit.executable]
  simp only [Option.map_some,Option.orElse,hit.named,hit.accessible]
  exact read

theorem data (hit : FunctionField m s.heap i o k (.data v false e c) fn) :
    Runs sys (Act.readAt m i k) s (.ok v) s :=
  hit.observe .done

theorem readOnly (hit : FunctionField m s.heap i o k (.data x false e c) fn) (v : Val) :
    Runs sys (Act.writeAt m i k v) s (.error .typeError) s := by
  rw [Act.writeAt,Runs.read_iff,hit.path,Module.callableIn,hit.dynamic,hit.executable,hit.lookup.run]
  cases eq : fn.name with
  | none => have yes := hit.named; rw [eq] at yes; cases yes
  | some =>
    rw [Option.map_some,Option.orElse,eq]
    simp only [hit.accessible]
    exact .done

theorem inspect (hit : FunctionField m s.heap i o k d fn) :
    Runs sys (Transfer.inspect m i (·.own k)) s (.ok (some d)) s := by
  rw [Transfer.inspect,Runs.read_iff,hit.regular,hit.visible,hit.node]
  simp only [hit.field]
  exact .done

theorem after (hit : FunctionField m h i o k d fn) (next : Descriptor) :
    FunctionField m (updateOwn h i o k next) i (o.put k next) k next fn :=
  ⟨hit.dynamic,hit.executable,hit.named,Objects.Heap.node_setNode hit.node _,o.own_put k next,hit.regular⟩

theorem writable (hit : FunctionField m s.heap i o k (.data x true e c) fn)
    (plain : isArray s.heap i = false) (v : Val) :
    Runs sys (Act.writeAt m i k v) s (.ok v)
      {s with heap := updateOwn s.heap i o k (.data v true e c)} := by
  have data := Objects.writeData_iff.mp
    (Objects.WriteData.replace (v := v) hit.node hit.field)
  rw [Act.writeAt,Runs.read_iff,hit.path,Module.callableIn,hit.dynamic,hit.executable,
    hit.lookup.run,plain,data]
  cases eq : fn.name with
  | none => have yes := hit.named; rw [eq] at yes; cases yes
  | some =>
    rw [Option.map_some,Option.orElse,eq]
    simp only [hit.accessible]
    exact .write .done

end FunctionField
end JsProof.Flow
