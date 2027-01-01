import FlowMapStep
import FlowRanking

/-!
A total map rule for arbitrary finite input length and arbitrary holes.
The client supplies a proof for each actual callback, with both extra
arguments and the exact this value. The guarded rule then applies to the
source expression, including its dynamic property lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Mapping

structure Pointwise (sys : Machine) (i fn n : Nat) (xs ys : Items) : Prop where
  skip : ∀ k, k < n → xs k = none → ys k = none
  call : ∀ k x, k < n → xs k = some x →
    ∃ y, ys k = some y ∧ ∀ s,
      Runs sys (.send (.invoke fn .undef [x,num k,.object i])) s (.ok y) s

variable {m : Module} {sys : Machine} {h : Heap} {s : World} {i fn n k : Nat}
    {xs ys : Items} {cs : Contracts}

theorem Pointwise.step (f : Pointwise sys i fn n xs ys) (src : Source m h i n xs)
    (inside : k < n) (part : Partial m h s.heap n k ys) :
    ∃ u, Runs sys ((loop i fn h.nodes.length n).tick m {} k) s (.ok (.more {}))
        {s with heap := u} ∧ Partial m h u n (k+1) ys := by
  have regular := (part.extendsHeap.slot_path (src.slots k inside)).trans (src.regular _)
  have slot := part.extendsHeap.slot (src.slots k inside)
  cases seen : xs k with
  | none =>
    rw [seen] at slot
    exact ⟨s.heap,skipped regular slot fn _ _,part.skip inside (f.skip k inside seen)⟩
  | some x =>
    rw [seen] at slot
    obtain ⟨y,eq,called⟩ := f.call k x inside seen
    obtain ⟨u,written,valid⟩ := part.push (sys := sys) (s := s) src.small inside eq
    have ordinary := (part.extendsHeap.callable m i).trans src.ordinary
    exact ⟨u,tapped ordinary regular slot (called s) written n,valid⟩

theorem Pointwise.scan (f : Pointwise sys i fn n xs ys) (src : Source m h i n xs)
    (part : Partial m h s.heap n k ys) {count : Nat} (atEnd : k + count = n) :
    ∃ t, Runs sys ((loop i fn h.nodes.length n).scan m {} k count) s
      (.ok (.object h.nodes.length)) {s with heap := t} ∧ Output m h t n ys := by
  induction count generalizing k s with
  | zero =>
    have ready : Partial m h s.heap n n ys := by rw [Nat.add_zero] at atEnd; rwa [atEnd] at part
    exact ⟨s.heap,.done,ready.extendsHeap,ready.shape,ready.prior⟩
  | succ count ih =>
    have inside : k < n := by
      rw [← atEnd]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    obtain ⟨u,step,next⟩ := f.step (s := s) src inside part
    obtain ⟨t,tail,valid⟩ := ih (s := {s with heap := u}) (k := k+1)
      next (by rw [Nat.succ_add]; exact atEnd)
    have index : (loop i fn h.nodes.length n).index k = k := Nat.zero_add _
    refine ⟨t,?_,valid⟩
    rw [Callback.Loop.scan_succ,index]
    exact step.thenDo tail

theorem Pointwise.map (f : Pointwise sys i fn n xs ys) (src : Source m s.heap i n xs)
    (callable : (Module.callableAt m fn).isSome = true) :
    ∃ t, Runs sys (Callback.execute m .map (.object i) [.object fn]) s
      (.ok (.object s.heap.nodes.length)) {s with heap := t} ∧ Output m s.heap t n ys := by
  let u := {s with heap := ArrayStore.fresh m s.heap n}
  obtain ⟨t,tail,valid⟩ := f.scan (s := u) src (Partial.initial m s.heap src.small ys)
    (Nat.zero_add n)
  exact ⟨t,(src.prepared callable).thenDo tail,valid⟩

theorem Pointwise.invoke (f : Pointwise (guarded m cs) i fn n xs ys)
    (src : Source m s.heap i n xs) (callable : (Module.callableAt m fn).isSome = true) :
    ∃ t, Runs (guarded m cs)
      (.send (.invoke (Module.builtin m 0) (.object i) [.object fn])) s
      (.ok (.object s.heap.nodes.length)) {s with heap := t} ∧ Output m s.heap t n ys := by
  let body : World := ⟨s.heap,[[]],.object i⟩
  obtain ⟨t,ran,valid⟩ := f.map (s := body) src callable
  obtain ⟨foreign,method⟩ := Module.builtin_hit (p := ("map",.map)) (offset := 0) m rfl
  refine ⟨t,Runs.send_iff.mpr ⟨?_,?_⟩,valid⟩
  · change permit m cs (.invoke (Module.builtin m 0) (.object i) [.object fn]) s
    rw [permit,foreign]
    trivial
  · change Runs _ (expand m (.invoke (Module.builtin m 0) (.object i) [.object fn])) _ _ _
    rw [expand,foreign,method]
    exact .read (.write (ran.bind (.read (.write .done))))

theorem Pointwise.expression (f : Pointwise (guarded m cs) i fn n xs ys)
    (src : Source m s.heap i n xs) (callable : (Module.callableAt m fn).isSome = true)
    {array callback : Expr}
    (base : Runs (guarded m cs) (eval m array) s (.ok (.object i)) s)
    (arg : Runs (guarded m cs) (eval m callback) s (.ok (.object fn)) s) :
    ∃ t, Runs (guarded m cs) (eval m (.call (.get array (key "map")) [callback])) s
      (.ok (.object s.heap.nodes.length)) {s with heap := t} ∧ Output m s.heap t n ys := by
  obtain ⟨t,call,valid⟩ := f.invoke (s := s) src callable
  refine ⟨t,Runs.callValue (base.memberRef _) ?_ (Runs.argumentsCons arg .done) call,valid⟩
  exact src.method.read src.ordinary (src.regular _)

end JsProof.Flow.Mapping
