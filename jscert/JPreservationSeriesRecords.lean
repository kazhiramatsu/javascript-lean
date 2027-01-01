import JPreservationSeriesHandler

/-!
After any finite series of handlers, query the fresh slots by position.
Reusing a name does not overwrite an older record. Every object and
every slot outside the allocated interval remains unchanged.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Total.Heap Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


def install (s : T) (n : Nat) : List Handler → T
  | [] => s
  | b :: bs => install (b.write s n) (n+1) bs

structure Recorded (s : T) (n : Nat) (bs : List Handler) (t : T) : Prop where
  next : Allocation t (n + bs.length)
  objects : t.atN 0 = s.atN 0
  outside : ∀ k, (∀ i, i < bs.length → k ≠ index (n+i)) →
    getKey (t.atN 1) k = getKey (s.atN 1) k
  inside : ∀ i b, bs[i]? = some b →
    getKey (t.atN 1) (index (n+i)) = envDecl (Catch.cell b.key b.value)

variable {n i : Nat} {s t : T} {bs : List Handler} {b : Handler}

theorem Recorded.read (r : Recorded s n bs t) (pos : bs[i]? = some b) :
    Catch.lookupBinding t (n+i) b.key = pair Catch.fixedKey b.value := by
  unfold Catch.lookupBinding
  rw [r.inside i b pos]
  exact getKey_put nilV b.key (pair Catch.fixedKey b.value) _

theorem Recorded.changed (r : Recorded s n bs t) (alloc : Allocation s n)
    (ne : bs ≠ []) : t ≠ s := by
  intro equal
  have count := r.next.counter
  rw [equal,alloc.counter] at count
  have same := index_inj.mp count
  cases bs
  · exact ne rfl
  · simp only [List.length_cons] at same
    omega

theorem install_exact (alloc : Allocation s n) (bs : List Handler) :
    Recorded s n bs (install s n bs) := by
  induction bs generalizing s n with
  | nil =>
    refine ⟨alloc,rfl,fun _ _ => rfl,?_⟩
    intro i b found
    cases i <;> cases found
  | cons head rest ih =>
    have step := alloc.env_alloc nilV (envDecl (Catch.cell head.key head.value))
    have more := ih (s := head.write s n) step.2.1
    have shift (i : Nat) : n+1+i = n+(i+1) := by omega
    refine ⟨?_,more.objects.trans step.2.2.2.2,?_,?_⟩
    · rw [List.length_cons,← shift]
      exact more.next
    · intro k bound
      refine (more.outside k ?_).trans (step.2.2.2.1 k (bound 0 (by simp)))
      intro i lt
      rw [shift]
      exact bound (i+1) (Nat.succ_lt_succ lt)
    · intro i b found
      cases i with
      | zero =>
        have eq : head = b := Option.some.inj found
        subst b
        apply Eq.trans _ step.2.2.1
        apply more.outside
        intro j _ same
        have clash := index_inj.mp same
        omega
      | succ i =>
        rw [← shift]
        exact more.inside i b found

end JsProof.JSCert.Typed.Invariant.Script.Series
