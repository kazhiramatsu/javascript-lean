import ObjectArrayDenseFilterStep

/-!
ECMA-262 §23.1.3.8 on ordinary dense arrays and intrinsic species.
Arbitrary realizable lengths and arbitrary pure, total value callbacks.
The trace retains every callback and selected source value in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseFilter
open Dense (buffer events Suffix)
open DenseMap (field Frame Filled Grows ops)
open Arrays (maxLength)
variable {S : Type} {h t : Heap S} {i r k j : Nat} {p : Option ObjectId}
  {xs ys : List Value}

theorem visits (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (small : xs.length ≤ maxLength)
    (apart : i ≠ r) (ready : Growing h p r j) (bound : j ≤ k) (left : Suffix xs k ys) :
    ∃ t, Visits (loop call i fn r f p xs.length) h (cursor j) k
        ⟨.normal (.object r),t,events i fn k ys⟩ ∧
      Growing t p r (j+(ys.filter (keep f)).length) ∧ Frame h t r ∧
      (∀ a, a < j → field t r a = field h r a) ∧ Filled t r j (ys.filter (keep f)) := by
  induction ys generalizing h k j with
  | nil =>
    have same : k = xs.length := left.1
    subst k
    refine ⟨h,.done (Nat.lt_irrefl _),ready,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl,?_⟩
    intro a x bad
    cases bad
  | cons y ys ih =>
    obtain ⟨inside,atK,more⟩ := left.next
    by_cases yes : keep f y = true
    · rw [List.filter_cons,ite_eq_left yes]
      have room := Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le inside small)
      obtain ⟨u,made,valid,frame,cell,prior⟩ := append ready room y
      obtain ⟨t,steps,final,framed,first,tail⟩ :=
        ih ((frame.2 i apart).trans node) valid (Nat.succ_le_succ bound) more
      have step := tick call fn f node small inside atK r j u (j+1)
        ((ite_eq_left yes).trans made) (ite_eq_left yes)
      rw [List.length_cons,Nat.add_comm (ys.filter (keep f)).length 1,← Nat.add_assoc]
      refine ⟨t,.more inside step rfl steps,final,
        ⟨framed.1.trans frame.1,fun a ne => (framed.2 a ne).trans (frame.2 a ne)⟩,?_,?_⟩
      · intro a lt
        exact (first a (Nat.lt_succ_of_lt lt)).trans (prior a lt)
      · intro a v hit
        cases a with
        | zero =>
          cases hit
          exact (first j (Nat.lt_succ_self j)).trans cell
        | succ a =>
          rw [Nat.add_succ,← Nat.succ_add]
          exact tail a v hit
    · have no := yes
      rw [List.filter_cons,ite_eq_right no]
      have step := tick call fn f node small inside atK r j h j (ite_eq_right no) (ite_eq_right no)
      obtain ⟨t,steps,final,framed,first,tail⟩ := ih node ready (Nat.le.step bound) more
      exact ⟨t,.more inside step rfl steps,final,framed,first,tail⟩

structure Filtered (call : Calls S) (h t : Heap S) (i fn : ObjectId) (f : Value → Value)
    (p : Option ObjectId) (xs ys : List Value) : Prop where
  execution : Executes (ops call fn f p) h (request i fn)
    ⟨.normal (.object h.nodes.length),t,events i fn 0 xs⟩
  fresh : h.node h.nodes.length = none
  original : Grows h t
  shape : Growing t p h.nodes.length ys.length
  output : Filled t h.nodes.length 0 ys

theorem execute (call : Calls S) (fn : ObjectId) (f : Value → Value)
    (node : h.node i = some (buffer p xs)) (small : xs.length ≤ maxLength) :
    ∃ t, Filtered call h t i fn f p xs (xs.filter (keep f)) := by
  let a := Arrays.build p 0 []
  have fresh : h.node h.nodes.length = none := h.allocate_fresh a
  have distinct : ∀ j o, h.node j = some o → j ≠ h.nodes.length := by
    intro j o hit eq
    subst j
    cases fresh.symm.trans hit
  obtain ⟨t,steps,final,frame,_,out⟩ := visits call fn f (Heap.allocate_preserves node a)
    small (distinct _ _ node) (initial h p) (Nat.zero_le _) (Dense.start _)
  rw [Nat.zero_add] at final
  exact ⟨t,⟨.ready (prepared call fn f node small) steps,fresh,⟨frame.1,
    fun j o seen => (frame.2 j (distinct j o seen)).trans (Heap.allocate_preserves seen a)⟩,
    final,out⟩⟩

end JsProof.Objects.ArrayCallback.DenseFilter
