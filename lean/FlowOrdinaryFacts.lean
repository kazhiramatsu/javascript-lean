import FlowFunctionData

/-!
The ordinary function and its default prototype occupy two different
fresh slots. A named expression's private binding refers to the first
one. Neither object changes an existing property or older closure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)
namespace Closure

variable {s : World} {m : Module} {o : Object} {i : Nat}

theorem registered (s : World) (fn : Closure) (h : Heap) :
    closureAt (register s fn h).heap s.heap.nodes.length = some fn := by
  change Slots.findClosure _ ((_,_) :: _) = _
  rw [Slots.findClosure,ite_eq_left rfl]

theorem registered_other (s : World) (fn : Closure) (h : Heap)
    (other : i ≠ s.heap.nodes.length) :
    closureAt (register s fn h).heap i = closureAt s.heap i := by
  change Slots.findClosure _ ((_,_) :: _) = _
  rw [Slots.findClosure,ite_eq_right other]
  rfl

theorem ordinary_saved (s : World) (binding ps body name) :
    closureAt (ordinary s binding ps body name).heap s.heap.nodes.length =
      some (bind s binding ps body name .ordinary) :=
  registered _ _ _

theorem ordinary_node (s : World) (binding ps body name) :
    (ordinary s binding ps body name).heap.node s.heap.nodes.length =
      some (constructor ps name (s.heap.nodes.length + 1)) :=
  Objects.Heap.allocate_preserves (s.heap.node_allocate _) _

theorem prototype_node (s : World) (binding ps body name) :
    (ordinary s binding ps body name).heap.node (s.heap.nodes.length + 1) =
      some (prototype s.heap.nodes.length) := by
  let id := s.heap.nodes.length
  let h := (s.heap.allocate (constructor ps name (id+1))).2
  have len : h.nodes.length = id + 1 := List.length_append
  have hit : (h.allocate (prototype id)).2.node h.nodes.length = some (prototype id) :=
    h.node_allocate _
  rw [len] at hit
  exact hit

theorem ordinary_frame (binding ps body name) (hit : s.heap.node i = some o) :
    (ordinary s binding ps body name).heap.node i = some o ∧
      closureAt (ordinary s binding ps body name).heap i = closureAt s.heap i :=
  ⟨Objects.Heap.allocate_preserves (Objects.Heap.allocate_preserves hit _) _,
    registered_other _ _ _ (Nat.ne_of_lt (Objects.Heap.node_lt hit))⟩

theorem constructor_field (binding ps body units)
    (regular : Proxy.exotic s.heap s.heap.nodes.length = false)
    (fresh : Module.callableAt m s.heap.nodes.length = none) :
    FunctionField m (ordinary s binding ps body (some units)).heap s.heap.nodes.length
      (constructor ps (some units) (s.heap.nodes.length + 1)) (key "prototype")
      (.data (.object (s.heap.nodes.length + 1)) true false false)
      (bind s binding ps body (some units) .ordinary) :=
  ⟨fresh,ordinary_saved _ _ _ _ _,rfl,ordinary_node _ _ _ _ _,Objects.Object.own_put _ _ _,regular⟩

theorem constructor_backlink (s : World) (binding ps body name) :
    let t := ordinary s binding ps body name
    let i := s.heap.nodes.length
    i ≠ i + 1 ∧ t.heap.node (i+1) = some (prototype i) ∧
      (prototype i).own (key "constructor") = some (.data (.object i) true false true) :=
  ⟨Nat.ne_of_lt (Nat.lt_succ_self _),prototype_node _ _ _ _ _,rfl⟩

theorem private_name (s : World) (x ps body name) :
    let fn := bind s (some x) ps body name .ordinary
    Env.find x fn.frames = some ⟨x,.direct (.object s.heap.nodes.length),false⟩ := by
  have same : (x == x) = true := by
    change @decide _ (String.decEq x x) = true
    exact @decide_eq_true _ (String.decEq x x) rfl
  change Env.find x ([_] :: _) = _
  rw [Env.find,List.find?_cons]
  dsimp only
  rw [same]

theorem not_exported (s : World) (binding ps body name) :
    (ordinary s binding ps body name).frames = (Env.share s.frames s.heap.extra.cells).1 := rfl

theorem ordinary_receiver (s : World) (binding ps body name args h receiver) :
    ((bind s binding ps body name .ordinary).start args h receiver).receiver = receiver := rfl

theorem lexical_receiver (s : World) (ps body name args h receiver) :
    ((save s ps body name).start args h receiver).receiver = s.receiver := rfl

theorem method_saved (s : World) (id k kind ps body) :
    closureAt (method s id k kind ps body).heap s.heap.nodes.length =
      some (bind s none ps body (displayName kind k) (.method id)) :=
  registered _ _ _

theorem method_node (s : World) (id k kind ps body) :
    (method s id k kind ps body).heap.node s.heap.nodes.length =
      some (surface ps (displayName kind k)) := s.heap.node_allocate _

theorem method_receiver (s : World) (id k kind ps body args h receiver) :
    let fn := bind s none ps body (displayName kind k) (.method id)
    (fn.start args h receiver).receiver = receiver := rfl

theorem no_method_prototype (ps : List String) (name : Option Values.Text) :
    (surface ps name).own (key "prototype") = none := by cases name <;> rfl

end Closure
end JsProof.Flow
