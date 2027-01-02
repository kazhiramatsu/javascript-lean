import FlowLinear

/-!
An increasing counted loop, usable with arbitrary requests and state
changes. The cut exposes the complete boundary state at an arbitrary
offset. A read-only specialization characterizes success at every index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Counted
open Flow
variable {W Q R : Type} {sys : System W Q R} {s t : W}
  {step : Nat → Plan W Q R Unit} {i n m : Nat}

def visits (step : Nat → Plan W Q R Unit) (start : Nat) : Nat → Plan W Q R Unit
  | 0 => .done ()
  | n+1 => (visits step start n).bind fun _ => step (start+n)

theorem zero : Runs sys (visits step i 0) s () t ↔ s = t := by
  rw [visits,Runs.done_iff,and_iff_right rfl]

theorem next : Runs sys (visits step i (n+1)) s () t ↔
    ∃ u, Runs sys (visits step i n) s () u ∧ Runs sys (step (i+n)) u () t := by
  rw [visits,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,a,b⟩ => ⟨_,a,b⟩,fun ⟨_,a,b⟩ => ⟨(),_,a,b⟩⟩

theorem cut : Runs sys (visits step i (n+m)) s () t ↔
    ∃ u, Runs sys (visits step i n) s () u ∧ Runs sys (visits step (i+n) m) u () t := by
  induction m generalizing t with
  | zero =>
    constructor
    · intro a; exact ⟨_,a,zero.mpr rfl⟩
    · rintro ⟨_,a,b⟩; cases zero.mp b; exact a
  | succ m ih =>
    rw [Nat.add_succ,next]
    constructor
    · rintro ⟨_,a,b⟩
      obtain ⟨_,c,d⟩ := ih.mp a
      rw [← Nat.add_assoc] at b
      exact ⟨_,c,next.mpr ⟨_,d,b⟩⟩
    · rintro ⟨_,a,b⟩
      obtain ⟨_,c,d⟩ := next.mp b
      rw [Nat.add_assoc] at d
      exact ⟨_,ih.mpr ⟨_,a,c⟩,d⟩

theorem singleton : Runs sys (visits step i 1) s () t ↔ Runs sys (step i) s () t := by
  rw [next]
  constructor
  · rintro ⟨_,a,b⟩; cases zero.mp a; exact b
  · exact fun b => ⟨_,zero.mpr rfl,b⟩

/-- Each visit can be observed in isolation if the body is read only.
No commutativity assumption on effects is needed to use cut. -/
theorem stable {P : Nat → Prop}
    (body : ∀ {j u}, Runs sys (step j) s () u ↔ P j ∧ s = u) :
    Runs sys (visits step 0 n) s () t ↔ (∀ j, j < n → P j) ∧ s = t := by
  induction n generalizing t with
  | zero =>
    rw [zero]
    exact ⟨fun h => ⟨fun j lt => (Nat.not_lt_zero j lt).elim,h⟩,And.right⟩
  | succ n ih =>
    rw [next,Nat.zero_add]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨prev,rfl⟩ := ih.mp head
      obtain ⟨last,eq⟩ := body.mp tail
      refine ⟨?_,eq⟩
      intro j lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
      · exact last
      · exact prev j before
    · rintro ⟨all,eq⟩
      exact ⟨s,ih.mpr ⟨fun j lt => all j (Nat.lt_succ_of_lt lt),rfl⟩,
        body.mpr ⟨all n (Nat.lt_succ_self n),eq⟩⟩

end JsProof.JSCert.Registered.Counted
