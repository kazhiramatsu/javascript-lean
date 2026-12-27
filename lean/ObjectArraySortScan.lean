import ObjectArraySortPlan

/-! An execution proof records every observed index up to completion
or the first exception. Fuel limits the number of visited indices.
The semantic judgment has no fuel parameter. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

variable {S : Type}

def scan (ops : Ops S) (p : Plan) (h : Heap S) (k : Nat) (acc : List Value) :
    Nat → Option (Outcome S (List Value))
  | 0 => if k < p.length then none else some (.normal acc,h)
  | fuel+1 =>
    if k < p.length then
      (advance ops p h k acc).bind fun step =>
        Outcome.bind step fun values next => scan ops p next (k+1) values fuel
    else some (.normal acc,h)

inductive Visits (ops : Ops S) (p : Plan) : Heap S → Nat → List Value → Outcome S (List Value) → Nat → Prop
  | done : ¬ k < p.length → Visits ops p h k a (.normal a,h) 0
  | typeError : k < p.length → advance ops p h k a = some (.typeError,t) →
      Visits ops p h k a (.typeError,t) 1
  | thrown : k < p.length → advance ops p h k a = some (.throwValue e,t) →
      Visits ops p h k a (.throwValue e,t) 1
  | more : k < p.length → advance ops p h k a = some (.normal b,t) →
      Visits ops p t (k+1) b out work → Visits ops p h k a out (work+1)

variable {ops : Ops S} {p : Plan} {h t : Heap S} {k work fuel other : Nat}
  {a b : List Value} {out result : Outcome S (List Value)}

theorem Visits.run (steps : Visits ops p h k a out work) (room : work ≤ fuel) :
    scan ops p h k a fuel = some out := by
  induction steps generalizing fuel with
  | done no => cases fuel <;> rw [scan,ite_eq_right no]
  | typeError yes bad | thrown yes bad =>
    cases fuel with
    | zero => cases room
    | succ n => rw [scan,ite_eq_left yes,bad]; rfl
  | more yes got _ ih =>
    cases fuel with
    | zero => cases room
    | succ n => rw [scan,ite_eq_left yes,got]; exact ih (Nat.le_of_succ_le_succ room)

theorem scan_iff : scan ops p h k a fuel = some out ↔
    ∃ work, Visits ops p h k a out work ∧ work ≤ fuel := by
  refine ⟨?_,fun ⟨_,steps,room⟩ => steps.run room⟩
  induction fuel generalizing h k a with
  | zero =>
    rw [scan]
    split
    · intro bad; cases bad
    · next stop => intro ok; cases ok; exact ⟨0,.done stop,Nat.le_refl _⟩
  | succ fuel ih =>
    rw [scan]
    split
    · next yes =>
      intro ok
      obtain ⟨⟨reply,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
      cases reply with
      | typeError =>
        cases rest
        exact ⟨1,.typeError yes read,Nat.succ_le_succ (Nat.zero_le _)⟩
      | throwValue =>
        cases rest
        exact ⟨1,.thrown yes read,Nat.succ_le_succ (Nat.zero_le _)⟩
      | normal b =>
        obtain ⟨cost,visits,enough⟩ := ih rest
        exact ⟨_,.more yes read visits,Nat.succ_le_succ enough⟩
    · next stop => intro ok; cases ok; exact ⟨0,.done stop,Nat.zero_le _⟩

theorem Visits.deterministic (a₁ : Visits ops p h k a out work)
    (a₂ : Visits ops p h k a result other) : out = result :=
  Option.some.inj ((a₁.run (Nat.le_add_right _ other)).symm.trans
    (a₂.run (Nat.le_add_left _ work)))

theorem Visits.bound (steps : Visits ops p h k a out work) : work ≤ p.length - k := by
  induction steps with
  | done => exact Nat.zero_le _
  | typeError yes _ | thrown yes _ => exact Nat.sub_pos_of_lt yes
  | more yes _ _ ih =>
    rw [Nat.sub_succ] at ih
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih
      (Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt yes))))

theorem Visits.complete (steps : Visits ops p h k a out work) :
    scan ops p h k a (p.length-k) = some out := steps.run steps.bound

theorem normal_count (steps : Visits ops p h k a (.normal b,t) work) :
    work = p.length - k := by
  generalize eq : (Completion.normal b,t) = out at steps
  induction steps with
  | done endPos => exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt endPos)).symm
  | typeError | thrown => cases eq
  | more valid _ _ ih =>
    rw [ih eq,Nat.sub_succ]
    exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt valid)

theorem scan_monotone (ok : scan ops p h k a fuel = some out) (more : fuel ≤ other) :
    scan ops p h k a other = some out := by
  obtain ⟨count,steps,room⟩ := scan_iff.mp ok
  exact steps.run (Nat.le_trans room more)

end JsProof.Objects.ArraySort
