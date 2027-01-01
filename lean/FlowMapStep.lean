import FlowMapShape

/-!
Each present element causes exactly one actual callback, followed by a
definition on the new array. Holes require no callback or write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Mapping
open Objects (Descriptor Search)
open Objects.Arrays (maxLength)
open Objects.Assign (indexKey)
open Objects.ArrayCallback.DenseMap (Fresh field create)

variable {m : Module} {sys : Machine} {s : World} {i fn r n k : Nat} {x y : Val}
  {xs : Items} {h t : Heap}

theorem create_run (small : k < maxLength)
    (made : create s.heap r k y = some (.normal (),t)) :
    Runs sys (ArrayStore.create r k y) s (.ok ()) {s with heap := t} ∧
      t.nodes.length = s.heap.nodes.length := by
  obtain ⟨o,node,rest⟩ := Objects.Assign.bind_some_iff.mp made
  obtain ⟨⟨len,w⟩,size,tail⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨u,entry,eq⟩ := Objects.Assign.bind_some_iff.mp tail
  cases eq
  refine ⟨?_,List.length_set⟩
  unfold ArrayStore.create ArrayStore.install
  apply Runs.read
  rw [ArrayStore.modify,node]
  dsimp only
  rw [size]
  dsimp only
  rw [ite_eq_right (Objects.Arrays.indexKey_not_length small)]
  change Objects.Arrays.element o len w (indexKey k) {value := some y, writable := some true, enumerable := some true, configurable := some true} = _ at entry
  rw [entry]
  exact .write .done

theorem skipped (regular : Proxy.barrier s.heap i (indexKey k) = none)
    (missing : Slot s.heap i k none) (fn r n : Nat) :
    Runs sys ((loop i fn r n).tick m {} k) s (.ok (.more {})) s := by
  have miss : Search s.heap i (indexKey k) s.heap.nodes.length none := missing
  have absent : Runs sys (Callback.has i (indexKey k)) s (.ok false) s := by
    rw [Callback.has]
    apply Runs.read
    rw [regular,miss.run]
    exact .done
  have observe : Runs sys ((loop i fn r n).probe m k) s (.ok none) s :=
    absent.thenDo .done
  exact observe.thenDo .done

theorem tapped (plain : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i (indexKey k) = none) (data : Slot s.heap i k (some x))
    (called : Runs sys (.send (.invoke fn .undef [x,num k,.object i])) s (.ok y) s)
    (stored : Runs sys (ArrayStore.create r k y) s (.ok ()) {s with heap := t}) (n : Nat) :
    Runs sys ((loop i fn r n).tick m {} k) s (.ok (.more {})) {s with heap := t} := by
  obtain ⟨owner,w,e,c,seen⟩ := data
  have present : Runs sys (Callback.has i (indexKey k)) s (.ok true) s := by
    rw [Callback.has]
    apply Runs.read
    rw [regular,seen.run]
    exact .done
  have get : Runs sys (Act.readAt m i (indexKey k)) s (.ok x) s := .readFound plain regular seen .done
  have observe : Runs sys ((loop i fn r n).probe m k) s (.ok (some x)) s :=
    present.thenDo (get.thenDo .done)
  have callback : Runs sys ((loop i fn r n).present {} k x) s (.ok (.more {}))
      {s with heap := t} :=
    called.thenDo (stored.thenDo .done)
  exact observe.thenDo callback

structure Partial (m : Module) (h t : Heap) (n k : Nat) (ys : Items) : Prop where
  extendsHeap : Extends h t
  shape : Fresh t (proto m) h.nodes.length n k
  prior : ∀ j, j < k → field t h.nodes.length j = (ys j).map Descriptor.fresh

theorem Partial.initial (m : Module) (h : Heap) (small : n ≤ maxLength) (ys : Items) :
    Partial m h (ArrayStore.fresh m h n) n 0 ys := by
  refine ⟨Extends.fresh h n m,?_,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  obtain ⟨o,node,proto',ex,size,holes⟩ :=
    Objects.ArrayCallback.DenseMap.initial h (proto m) small
  exact ⟨o,node,proto',ex,size,holes⟩

theorem Partial.skip {ys : Items} (part : Partial m h t n k ys)
    (inside : k < n) (hole : ys k = none) : Partial m h t n (k+1) ys := by
  obtain ⟨o,node,a,b,c,holes⟩ := part.shape
  refine ⟨part.extendsHeap,⟨o,node,a,b,c,fun j past => holes j (Nat.le_trans
    (Nat.le_succ k) past)⟩,?_⟩
  intro j past
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ past) with lt | rfl
  · exact part.prior _ lt
  · rw [hole,field,node]
    exact holes _ (Nat.le_refl _) inside

theorem Partial.push {ys : Items} (part : Partial m h s.heap n k ys)
    (small : n ≤ maxLength) (inside : k < n) (next : ys k = some y) :
    ∃ u, Runs sys (ArrayStore.create h.nodes.length k y) s (.ok ()) {s with heap := u} ∧
      Partial m h u n (k+1) ys := by
  obtain ⟨u,made,shape,frame,new,old⟩ :=
    Objects.ArrayCallback.DenseMap.extend part.shape small inside y
  have done := create_run (sys := sys) (s := s) (Nat.lt_of_lt_of_le inside small) made
  refine ⟨u,done.1,part.extendsHeap.after done.2 frame,shape,?_⟩
  intro j past
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ past) with lt | rfl
  · exact (old j lt).trans (part.prior j lt)
  · rw [next]
    exact new

end JsProof.Flow.Mapping
