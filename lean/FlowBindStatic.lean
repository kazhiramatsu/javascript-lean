import FlowBindStages
import FlowHeap

/-! Bind an arbitrary static declaration, with its original name
and formal count. The actual result object has ordinary, configurable
metadata and an executable entry. Allocation preserves every old node. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Binding
open Objects (Object)
open Objects.BoundProperties (info lengthKey nameKey make)
open Objects.BoundMetadata (SetInfo shell lengthValue nameValue label)
variable {m : Module} {cs : Contracts} {h t : Heap} {sys : Machine} {s u : World}
  {fn : Decl} {o : Object} {i j : Nat} {r v : Val} {args : List Val}

theorem added {k : Key} (seen : h.node j = some o)
    (openForWrite : o.extensible = true) (absent : o.own k = none) (v : Val) :
    SetInfo h j k v (h.setNode j (o.put k (info v))) :=
  ⟨_,_,seen,absent,Objects.Properties.define_iff.mp
    ((Objects.Properties.create_iff absent).mpr ⟨rfl,openForWrite,rfl⟩),rfl⟩

theorem staticLookup (hit : Module.functionAt m i = some fn) (s : World) (sys : Machine) :
    Runs sys (Act.readAt m i lengthKey) s (.ok (num fn.params.length)) s ∧
    Runs sys (Act.readAt m i nameKey) s (.ok (text fn.functionName)) s ∧
    Runs sys (Act.readAt m i (key "bind")) s (.ok (.object (bindId m))) s := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [Act.readAt,Runs.read_iff,Module.callableIn,Module.callableAt,hit] <;>
    cases Proxy.exotic s.heap i <;> exact .done

theorem staticEnabled (hit : Module.functionAt m i = some fn) (h : Heap) :
    Forward.enabled m h i = true := by
  rw [Forward.enabled,Module.callableIn,Module.callableAt,hit]
  rfl

theorem method (on : Forward.enabled m s.heap i = true)
    (direct : externalTarget m s.heap i = false)
    (ok : Stages (guarded m cs) m i r args (Forward.context s i) (.ok j) u) :
    Runs (guarded m cs) (.send (.invoke (bindId m) (.object i) (r::args))) s
      (.ok (.object j)) {s with heap := u.heap} := by
  rw [bindId,Runs.native_iff (name := "bind") (op := .bind) rfl]
  refine ⟨u,?_,rfl⟩
  change Runs _ (run m r args (.object i)) (Forward.context s i) _ _
  rw [run,Runs.read_iff]
  change Runs _ (if Forward.enabled m s.heap i then _ else _) _ _ _
  rw [ite_eq_left on]
  dsimp only
  change externalTarget m (Forward.context s i).heap i = false at direct
  rw [direct]
  exact (stages_iff.mpr ok).thenDo .done

def staticSlots (i : Nat) (fn : Decl) (r : Val) (args : List Val) : BoundFunction :=
  ⟨i,r,args,Objects.BoundProperties.label fn.functionName⟩

structure Made (m : Module) (h t : Heap) (i : Nat) (fn : Decl) (r : Val)
    (args : List Val) : Prop where
  ready : Present m t h.nodes.length (staticSlots i fn r args)
  size : t.nodes.length = h.nodes.length + 1
  previous : ∀ k a, h.node k = some a → t.node k = some a
  cell : ∃ a, h.node i = some a ∧ t.node h.nodes.length =
    some (make a.prototype fn.params.length args.length fn.functionName)
  bindings : t.extra.cells = h.extra.cells
  code : t.extra.closures = h.extra.closures
  tags : t.extra.arrays = h.extra.arrays
  prior : ∀ k, k ≠ h.nodes.length → boundAt t k = boundAt h k

theorem staticStages (hit : Module.functionAt m i = some fn)
    (node : s.heap.node i = some o) (fresh : Module.callableAt m s.heap.nodes.length = none)
    (free : closureAt s.heap s.heap.nodes.length = none) (finite : fn.params.length ≤ 2^53)
    (fits : (Objects.BoundProperties.label fn.functionName).length ≤ 9007199254740991)
    (r : Val) (args : List Val) (sys : Machine) :
    ∃ u, Stages sys m i r args s (.ok s.heap.nodes.length) u ∧ Made m s.heap u.heap i fn r args := by
  let j := s.heap.nodes.length
  let empty := shell o
  let v := lengthValue args.length (num fn.params.length)
  let first := empty.put lengthKey (info v)
  let w := nameValue (text fn.functionName)
  let last := first.put nameKey (info w)
  let a := (s.heap.allocate empty).2
  let b := a.setNode j first
  let d := b.setNode j last
  let t := register j (staticSlots i fn r args) d
  have allocated : a.node j = some empty := Objects.Heap.node_allocate _ _
  have measured : b.node j = some first := Objects.Heap.node_setNode allocated _
  have marked : d.node j = some last := Objects.Heap.node_setNode measured _
  refine ⟨{s with heap := t},?_,?_⟩
  · refine ⟨o,node,?_⟩
    dsimp only
    have own : ((Module.callableAt m i).isSome || (o.own lengthKey).isSome) = true := by
      rw [Module.callableAt,hit]; rfl
    rw [ite_eq_left own]
    refine .inr ⟨_,_,(staticLookup hit _ _).1,b,added allocated rfl rfl _,?_⟩
    exact .inr ⟨_,_,(staticLookup hit _ _).2.1,fits,d,added measured rfl rfl _,rfl,rfl⟩
  · refine ⟨Present.install (h := d) fresh free _,?_,?_,⟨o,node,?_⟩,rfl,rfl,rfl,
      fun k ne => retained d _ ne⟩
    · change (((s.heap.nodes ++ [empty]).set j first).set j last).length = _
      rw [List.length_set,List.length_set,List.length_append]
      rfl
    · intro k obj was
      have ne := Nat.ne_of_lt (Objects.Heap.node_lt was)
      change (b.setNode j last).node k = _
      rw [Objects.Heap.node_setNode_other _ ne _]
      change (a.setNode j first).node k = _
      rw [Objects.Heap.node_setNode_other _ ne _]
      exact Objects.Heap.allocate_preserves was _
    · change d.node j = _
      rw [marked]
      have length : v = num (fn.params.length - args.length) :=
        congrArg (fun n => Objects.Value.primitive (.number n))
          (Objects.BoundMetadata.exact_length finite args.length)
      dsimp only [last,first]
      rw [length]
      rfl

theorem createStatic (before : Extension m s.heap)
    (hit : Module.functionAt m i = some fn) (finite : fn.params.length ≤ 2^53)
    (fits : (Objects.BoundProperties.label fn.functionName).length ≤ 9007199254740991)
    (r : Val) (args : List Val) (cs : Contracts) :
    ∃ h, Runs (guarded m cs) (.send (.invoke (bindId m) (.object i) (r::args))) s
        (.ok (.object s.heap.nodes.length)) {s with heap := h} ∧
      Made m s.heap h i fn r args := by
  have lt : i < s.heap.nodes.length := by
    apply Nat.lt_of_not_ge
    intro large
    have below : m.length < i := Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Module.native_end m)))
        before.after_intrinsics) large
    rw [Module.past_functions below] at hit
    cases hit
  obtain ⟨o,node⟩ := heap_valid_of_lt lt
  have free : closureAt s.heap s.heap.nodes.length = none := by
    rw [closureAt,before.lexical.1]; rfl
  obtain ⟨u,ok,built⟩ := staticStages (s := Forward.context s i) hit node
    (Module.past_builtins (Nat.le_of_lt before.after_intrinsics)) free finite fits r args (guarded m cs)
  have direct : externalTarget m s.heap i = false := by
    rw [externalTarget,Module.callableAt,hit]
    exact Bool.and_false _
  exact ⟨_,method (staticEnabled hit _) direct ok,built⟩

end Binding
end JsProof.Flow
