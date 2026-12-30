import ObjectDateOffsetQuery

/-! Count Date visits and assertions without materializing a trace.
Every transition retains its before and after worlds. The exact-cost
property contains existence, uniqueness of counts, and heap extension. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Dates.VisitLoop
variable {S : Type}

abbrev Action (S : Type) := World S → World S → Nat → Nat → Prop

def Total (a : Action S) (visits tests : Nat) :=
  ∀ w, ∃ t, a w t visits tests

structure Exact (a : Action S) (visits tests : Nat) : Prop where
  total : Total a visits tests
  bounded : ∀ {w t d c}, a w t d c → d = visits ∧ c = tests ∧ w.extendsHeap t

def Done : Action S := fun w t d c => w = t ∧ d = 0 ∧ c = 0

def Then (a b : Action S) : Action S := fun w t d c =>
  ∃ u i j k l, a w u i j ∧ b u t k l ∧ d = i + k ∧ c = j + l

theorem done : Exact (Done (S:=S)) 0 0 := by
  refine ⟨fun w => ⟨w,rfl,rfl,rfl⟩,?_⟩
  intro w t d c h
  obtain ⟨rfl,x,y⟩ := h
  exact ⟨x,y,World.refl _⟩

theorem Exact.then_do {a b : Action S} (one : Exact a da ca) (two : Exact b db cb) :
    Exact (Then a b) (da+db) (ca+cb) := by
  constructor
  · intro w
    obtain ⟨u,first⟩ := one.total w
    obtain ⟨t,last⟩ := two.total u
    exact ⟨t,u,da,ca,db,cb,first,last,rfl,rfl⟩
  · intro w t d c h
    obtain ⟨u,i,j,k,l,first,last,rfl,rfl⟩ := h
    obtain ⟨rfl,rfl,pre⟩ := one.bounded first
    obtain ⟨rfl,rfl,post⟩ := two.bounded last
    exact ⟨rfl,rfl,World.append pre post⟩

def Loop (body : Nat → Action S) : Nat → Nat → Action S
  | _,0 => Done
  | i,n+1 => Then (body i) (Loop body (i+1) n)

theorem loop {body : Nat → Action S} {start width : Nat}
    (each : ∀ i, start ≤ i → i < start+width → Exact (body i) d c) :
    Exact (Loop body start width) (width*d) (width*c) := by
  induction width generalizing start with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact done
  | succ width ih =>
    have first := each start (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    have tail := ih (start:=start+1) fun i lower upper => each i
      (Nat.le_trans (Nat.le_succ _) lower)
      (by rw [Nat.add_right_comm] at upper;exact upper)
    rw [Loop,Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ d,Nat.add_comm _ c]
    exact first.then_do tail

theorem reached {body : Nat → Action S} {start width : Nat}
    (run : Loop body start width w t d c) (lo : start ≤ i) (hi : i < start+width) :
    ∃ a b x y, body i a b x y := by
  induction width generalizing start w d c with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ width ih =>
    obtain ⟨u,x,y,p,q,first,last,_,_⟩ := run
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => cases eq;exact ⟨_,_,_,_,first⟩
    | inr later =>
      refine ih last later ?_
      rw [Nat.add_right_comm]
      exact hi

end JsProof.Objects.Dates.VisitLoop
