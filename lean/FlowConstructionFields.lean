import FlowConstructionTarget
import FlowInstall

/-! An instance field is an ordinary write. A missing own descriptor
does not suffice because a prototype could supply a setter or a barrier. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor Search)

variable {m : Module} {h : Heap} {o : Object} {i j p : Nat} {k : Key}
  {sys : Machine} {s t u : World} {v : Val}

theorem Extension.fixed (before : Extension m h) (entry : (Module.initial m).heap.node i = some o) :
    h.node i = some o := by
  obtain ⟨tail,eq⟩ := before.registry
  suffices ∀ ns a, (⟨ns,h.extra⟩ : Heap).node a = some o →
      (⟨ns ++ tail,h.extra⟩ : Heap).node a = some o by
    have hit := this (Module.initial m).heap.nodes i entry
    rw [Objects.Heap.node,eq]
    exact hit
  intro ns
  induction ns with
  | nil => intro a bad; cases a <;> cases bad
  | cons x xs ih =>
    intro a hit
    cases a with
    | zero => exact hit
    | succ a => exact ih a hit

theorem Vacant.write (slot : Vacant m s.heap i o k)
    (regular : Proxy.barrier s.heap i k = none) (miss : Search s.heap i k s.heap.nodes.length none)
    (away : i ≠ Module.arrayProto m) (normal : k ≠ Objects.Prototypes.legacyKey) (v : Val) :
    Runs sys (Act.writeAt m i k v) s (.ok v)
      {s with heap := updateOwn s.heap i o k (.fresh v)} := by
  have data := Objects.writeData_iff.mp
    (Objects.WriteData.create (v := v) slot.node slot.absent slot.extensible)
  rw [Act.writeAt,Runs.read_iff,regular,slot.ordinary,slot.plain,data,miss.run]
  dsimp only
  rw [ite_eq_right normal,decide_eq_false slot.distinct,decide_eq_false away]
  exact .write .done

namespace Construction

def shell (p : Nat) : Object := {prototype := some p}

def instanceHeap (h : Heap) (p : Nat) := (h.allocate (shell p)).2

def installed (h : Heap) (p : Nat) (k : Key) (v : Val) :=
  (h.allocate ((shell p).put k (.fresh v))).2

theorem vacancy (before : Extension m h) (p : Nat) (k : Key) :
    Vacant m (instanceHeap h p) h.nodes.length (shell p) k :=
  ⟨before.freshObject _,Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) before.after_intrinsics),
    h.node_allocate _,rfl,rfl,before.untagged,before.regular _⟩

theorem miss (before : Extension m h) (parent : h.node p = some o)
    (positive : 0 < p) (next : o.prototype = some 0) (absent : o.own k = none) :
    Search (instanceHeap h p) h.nodes.length k (instanceHeap h p).nodes.length none := by
  have root : h.node 0 = some {} := before.root (s := {heap := h})
  have enough := Nat.lt_of_le_of_lt positive (Objects.Heap.node_lt parent)
  have size : (instanceHeap h p).nodes.length = h.nodes.length + 1 := List.length_append
  rw [size]
  apply Search.parent (h.node_allocate _) rfl (Eq.refl (some p))
  apply Search.mono (more := h.nodes.length) (fuel := 2) _ enough
  exact .parent (Objects.Heap.allocate_preserves parent _) absent next
    (.missing (Objects.Heap.allocate_preserves root _) rfl rfl)

theorem initialize_field (before : Extension m h) (parent : h.node p = some o)
    (positive : 0 < p) (next : o.prototype = some 0) (absent : o.own k = none)
    (normal : k ≠ Objects.Prototypes.legacyKey) (v : Val) (frames : List Frame) (r : Val) :
    Runs sys (Act.writeAt m h.nodes.length k v) ⟨instanceHeap h p,frames,r⟩
      (.ok v) ⟨installed h p k v,frames,r⟩ := by
  have step := Vacant.write (sys := sys) (s := ⟨instanceHeap h p,frames,r⟩)
    (vacancy before p k) (Proxy.clear_path (h := instanceHeap h p) before.noProxies before.noErrors _ _) (miss before parent positive next absent)
    (Nat.ne_of_gt before.after_intrinsics) normal v
  change Runs sys _ _ _ ⟨(h.allocate (shell p)).2.setNode h.nodes.length
      ((shell p).put k (.fresh v)),frames,r⟩ at step
  rw [extend_last] at step
  exact step

theorem initialized (before : Extension m h) (p : Nat) (k : Key) (v : Val) :
    Own m (installed h p k v) h.nodes.length ((shell p).put k (.fresh v)) k (.fresh v) :=
  ⟨before.freshObject _,h.node_allocate _,(shell p).own_put k _,before.untagged,before.regular _⟩

theorem prototype {fn : Decl} (found : Module.functionAt m i = some fn)
    (atId : s.heap.node i = some o)
    (owns : o.own (key "prototype") = some (.data v true false false)) :
    Runs sys (Act.readAt m i (key "prototype")) s (.ok v) s := by
  have path : Search s.heap i (key "prototype") s.heap.nodes.length
      (some ⟨i,.data v true false false⟩) := by
    have lt := Objects.Heap.node_lt atId
    cases n : s.heap.nodes.length with
    | zero => rw [n] at lt; cases lt
    | succ _ => exact .own atId owns
  rw [Act.readAt,Runs.read_iff,Proxy.readBarrier,Module.callableIn,Module.callableAt,found,path.run]
  exact .done

theorem ready (before : Extension m s.heap) (plain : Module.callableAt m p = none)
    (atId : s.heap.node p = some o) : Ready m s p := by
  rw [Ready,Proxy.compactFunction,before.regular,before.registryOnly,plain,atId]
  exact ⟨rfl,rfl⟩

/-- Assemble a construction after argument evaluation. The following
prototype lookup can itself have changed the heap. -/
theorem instantiate {r : Route} {args : List Val} {out : Reply}
    (found : Runs sys (checked m i i) s (.ok r) s) (base : r.derived = false)
    (read : Runs sys (Act.readAt m r.newTarget (key "prototype")) s (.ok v) u)
    (usable : Ready m u (parent v))
    (ran : Runs sys (call r args u.heap.nodes.length) (freshWorld u (parent v)) out t) :
    Runs sys (direct m (.object i) args) s out t := by
  refine direct_iff.mpr (.inr ⟨_,_,found,?_⟩)
  change Built sys m r args s out t
  rw [Built,base]
  exact .inr ⟨_,_,read,usable,call_iff.mp ran⟩

end Construction

theorem Runs.construct {expr : Expr} {exprs : List Expr} {args : List Val} {w : World} {out : Reply}
    (get : Runs sys (eval m expr) s (.ok v) u)
    (actuals : Runs sys (arguments m exprs) u (.ok args) w)
    (construct : Runs sys (Construction.direct m v args) w out t) :
    Runs sys (eval m (.construct expr exprs)) s out t :=
  Construction.construction_iff.mpr (.inr ⟨_,_,get,.inr ⟨_,_,actuals,construct⟩⟩)

end JsProof.Flow
