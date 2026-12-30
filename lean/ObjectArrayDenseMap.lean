import ObjectArrayDenseMapStep

/-!
Array.prototype.map for any realizable dense intrinsic array and pure
value-only callback. The result has its own identity and element descriptors.
The trace retains the exact callback arguments including indices and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseMap
open Dense (buffer events Suffix)
open Arrays (maxLength)
variable {S : Type} {h t : Heap S} {i r k n : Nat} {p : Option ObjectId}
  {xs ys : List Value}

def Filled (h : Heap S) (r k : Nat) (xs : List Value) :=
  ∀ j x, Arrays.slot (xs.map some) j = some x → field h r (k+j) = some (.fresh x)

theorem visits (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (small : xs.length ≤ maxLength)
    (apart : i ≠ r) (ready : Fresh h p r xs.length k) (left : Suffix xs k ys) :
    ∃ t, Visits (loop call i fn r f p xs.length) h {} k ⟨.normal (.object r),t,events i fn k ys⟩ ∧
      Fresh t p r xs.length xs.length ∧ Frame h t r ∧
      (∀ j, j < k → field t r j = field h r j) ∧ Filled t r k (ys.map f) := by
  induction ys generalizing h k with
  | nil =>
    have same : k = xs.length := left.1
    subst k
    refine ⟨h,.done (Nat.lt_irrefl _),ready,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl,?_⟩
    intro j x bad
    cases bad
  | cons y ys ih =>
    obtain ⟨inside,atK,more⟩ := left.next
    obtain ⟨u,made,valid,frame,cell,prior⟩ := extend ready small inside (f y)
    obtain ⟨t,steps,final,framed,first,tail⟩ := ih ((frame.2 i apart).trans node) valid more
    refine ⟨t,.more inside (tick call fn f node small inside atK made) rfl steps,final,
      ⟨framed.1.trans frame.1,fun j ne => (framed.2 j ne).trans (frame.2 j ne)⟩,?_,?_⟩
    · intro j lt
      exact (first j (Nat.lt_succ_of_lt lt)).trans (prior j lt)
    · intro j v hit
      cases j with
      | zero =>
        cases hit
        exact (first k (Nat.lt_succ_self k)).trans cell
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact tail j v hit

def Grows (h t : Heap S) :=
  t.extra = h.extra ∧ ∀ j o, h.node j = some o → t.node j = some o

structure Mapped (call : Calls S) (h t : Heap S) (i fn : ObjectId) (f : Value → Value)
    (p : Option ObjectId) (xs : List Value) : Prop where
  execution : Executes (ops call fn f p) h (request i fn)
    ⟨.normal (.object h.nodes.length),t,events i fn 0 xs⟩
  fresh : h.node h.nodes.length = none
  original : Grows h t
  shape : Fresh t p h.nodes.length xs.length xs.length
  output : Filled t h.nodes.length 0 (xs.map f)

theorem execute (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (small : xs.length ≤ maxLength) :
    ∃ t, Mapped call h t i fn f p xs := by
  let a := Arrays.build p xs.length []
  have fresh : h.node h.nodes.length = none := h.allocate_fresh a
  have distinct : ∀ j o, h.node j = some o → j ≠ h.nodes.length := by
    intro j o hit eq
    subst j
    cases fresh.symm.trans hit
  obtain ⟨t,steps,final,frame,_,out⟩ := visits call fn f (Heap.allocate_preserves node a)
    small (distinct _ _ node) (initial h p small) (Dense.start _)
  exact ⟨t,⟨.ready (prepared call fn f node small) steps,fresh,⟨frame.1,
    fun j o seen => (frame.2 j (distinct j o seen)).trans (Heap.allocate_preserves seen a)⟩,
    final,out⟩⟩

end JsProof.Objects.ArrayCallback.DenseMap
