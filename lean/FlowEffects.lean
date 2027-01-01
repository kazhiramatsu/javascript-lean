import FlowHeap
import FlowRules

/-!
Local reasoning about ordinary data properties and arbitrary pre-state
heaps. Frame facts include the receiver's other keys, other identities
and both descriptor attributes. An inherited accessor keeps the original
receiver and threads the getter or setter's actual exit and post-store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor Search)

structure Own (m : Module) (h : Heap) (i : Nat) (o : Object) (k : Key) (d : Descriptor) : Prop where
  ordinary : Module.callableIn m h i = none
  node : h.node i = some o
  field : o.own k = some d
  plain : isArray h i = false
  regular : Proxy.exotic h i = false

def updateOwn (h : Heap) (i : Nat) (o : Object) (k : Key) (d : Descriptor) : Heap :=
  h.setNode i (o.put k d)

variable {m : Module} {h : Heap} {i j : Nat} {o : Object} {k q : Key} {d : Descriptor}
  {x v : Val} {w e c : Bool} {sys : Machine} {s t u : World}

theorem Extension.regular (ext : Extension m h) (id : Nat) : Proxy.exotic h id = false := by
  unfold Proxy.exotic Proxy.linked Proxy.link errorAt
  rw [ext.noProxies,ext.noErrors]
  rfl

theorem Own.path (hit : Own m h i o k d) : Proxy.barrier h i k = none :=
  Proxy.own_path hit.regular hit.node hit.field

theorem Own.lookup (hit : Own m h i o k d) :
    Search h i k h.nodes.length (some ⟨i,d⟩) := by
  have lt := Objects.Heap.node_lt hit.node
  cases len : h.nodes.length with
  | zero => rw [len] at lt; exact False.elim (Nat.not_lt_zero i lt)
  | succ _ => exact .own hit.node hit.field

theorem Own.after (hit : Own m h i o k d) (d' : Descriptor) :
    Own m (updateOwn h i o k d') i (o.put k d') k d' :=
  ⟨hit.ordinary,Objects.Heap.node_setNode hit.node _,o.own_put k d',hit.plain,hit.regular⟩

theorem Own.frame (hit : Own m h i o k d) (d' : Descriptor) :
    (∀ j, j ≠ i → (updateOwn h i o k d').node j = h.node j) ∧
    (∀ q, q ≠ k → (o.put k d').own q = o.own q) ∧
    (o.put k d').prototype = o.prototype ∧ (o.put k d').extensible = o.extensible ∧
    (updateOwn h i o k d').nodes.length = h.nodes.length ∧
    (updateOwn h i o k d').node i = some (o.put k d') :=
  ⟨fun _ ne => Objects.Heap.node_setNode_other _ ne _, fun _ ne => o.own_put_other ne _,
    rfl,rfl,List.length_set, (hit.after d').node⟩

theorem Runs.readFound {out : Reply}
    (ordinary : Module.callableIn m s.heap i = none) (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,d⟩))
    (descriptor : Runs sys (Act.readOwn i d) s out t) :
    Runs sys (Act.readAt m i k) s out t := by
  unfold Act.readAt
  apply Runs.read
  rw [Proxy.simple_read regular,ordinary,path.run]
  exact descriptor

theorem Own.read (hit : Own m s.heap i o k (.data v w e c)) :
    Runs sys (Act.readAt m i k) s (.ok v) s :=
  .readFound hit.ordinary hit.path hit.lookup .done

theorem Own.write (hit : Own m s.heap i o k (.data x true e c)) (v : Val) :
    Runs sys (Act.writeAt m i k v) s (.ok v)
      {s with heap := updateOwn s.heap i o k (.data v true e c)} := by
  unfold Act.writeAt
  apply Runs.read
  have data := Objects.writeData_iff.mp
    (Objects.WriteData.replace (v := v) hit.node hit.field)
  rw [hit.path,hit.ordinary,hit.plain,data,hit.lookup.run]
  exact .write .done

theorem Own.readonly (hit : Own m s.heap i o k (.data x false e c)) (v : Val) :
    Runs sys (Act.writeAt m i k v) s (.error .typeError) s := by
  unfold Act.writeAt
  apply Runs.read
  rw [hit.path,hit.ordinary,hit.lookup.run]
  exact .done

theorem Runs.getter {out : Reply} {g : Nat} {setter : Option Nat}
    (ordinary : Module.callableIn m s.heap i = none) (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length
      (some ⟨j,.accessor (some g) setter e c⟩))
    (call : Runs sys (.send (.invoke g (.object i) [])) s out t) :
    Runs sys (Act.readAt m i k) s out t :=
  .readFound ordinary regular path call

theorem Runs.setter {g : Option Nat} {setter : Nat} {out : Reply}
    (ordinary : Module.callableIn m s.heap i = none) (regular : Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length
      (some ⟨j,.accessor g (some setter) e c⟩))
    (call : Runs sys (.send (.invoke setter (.object i) [v])) s out t) :
    Runs sys (Act.writeAt m i k v) s (out.map (fun _ => v)) t := by
  unfold Act.writeAt
  apply Runs.read
  rw [regular,ordinary,path.run]
  change Runs sys (Act.bind (.send (.invoke setter (.object i) [v])) _) _ _ _
  unfold Act.bind
  apply call.bind
  cases out <;> exact .done

theorem Runs.memberRef {a : Expr} {x : Val}
    (base : Runs sys (eval m a) s (.ok x) t) (k : Key) :
    Runs sys (evaluate m (.get a k)) s (.ok (.ref (.member x (keyValue k)))) t := by
  rw [evaluate]
  exact base.thenDo .done

theorem Runs.member {a : Expr} {out : Reply}
    (base : Runs sys (eval m a) s (.ok (.object i)) u)
    (read : Runs sys (Act.readAt m i k) u out t) :
    Runs sys (eval m (.get a k)) s out t := by
  unfold eval force
  apply (base.memberRef k).thenDo
  change Runs sys (Act.member m (.object i) (keyValue k) (Act.readAt m)) _ _ _
  rw [Act.member,staticKey]
  exact read

theorem Runs.assignMember {a b : Expr} {y : Val} {z : World}
    (base : Runs sys (eval m a) s (.ok (.object i)) u)
    (rhs : Runs sys (eval m b) u (.ok v) z)
    (write : Runs sys (Act.writeAt m i k v) z (.ok y) t) :
    Runs sys (eval m (.assign (.get a k) b)) s (.ok y) t := by
  apply Runs.value
  rw [evaluate]
  apply (base.memberRef k).thenDo
  apply Runs.rvalue
  rw [assignment]
  apply rhs.thenDo
  change Runs sys (Act.member m (.object i) (keyValue k) (fun i k => Act.writeAt m i k v)) _ _ _
  rw [Act.member,staticKey]
  exact write

theorem Runs.discard {a : Expr}
    (value : Runs sys (eval m a) s (.ok v) t) :
    Runs sys (exec m (.expr a)) s (.ok ()) t := by
  rw [exec,Act.discard]
  exact value.thenDo .done

/-- A live one-property argument. The precondition can require an own
writable slot or a given accessor, without relying on a fabricated ID. -/
theorem Own.witness (m : Module) (k : Key) (d : Descriptor) (keyOK : k.Valid)
    (desc : validDescriptor m (Module.initial m).heap d) :
    ∃ h i o, Extension m h ∧ validValue h (.object i) ∧ Own m h i o k d := by
  let obj : Object := { prototype := some 0, properties := [(k,d)] }
  have record : RecordOK m (Module.initial m).heap obj := by
    refine ⟨Module.root_valid m,?_,?_,?_⟩
    · intro i eq
      cases eq
      rfl
    · exact List.Pairwise.cons (by intro x bad; cases bad) .nil
    · intro n a mem
      cases List.mem_singleton.mp mem
      exact ⟨keyOK,desc⟩
  let ext := Extension.initial m
  have linked := Objects.Heap.node_allocate (Module.initial m).heap obj
  refine ⟨_,_,obj,ext.allocate record,⟨obj,linked⟩,ext.freshObject obj,linked,?_,ext.untagged,(ext.allocate record).regular _⟩
  change (if k = k then some d else none) = _
  rw [ite_eq_left rfl]

end JsProof.Flow
