import ObjectArraySortWrites

/-! The relational account of SortIndexedProperties first captures all
values, then chooses a stably ordered permutation and only then writes.
Fuel bounds visited indices, including the failing read if any. No
writes are retracted after a setter or a deletion fails. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

variable {S : Type}

def invoke (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) :
    Option (Outcome S Value) := do
  let setup ← prepare ops h r
  Outcome.bind setup fun p t => do
    let observed ← scan ops p t 0 [] fuel
    Outcome.bind observed fun vs u => do
      let result ← sorted p.key vs
      let writes ← ArrayRange.perform ops.range u (script p result)
      return Outcome.map (fun _ => .object p.target) writes

inductive Executes (ops : Ops S) (h : Heap S) (r : Request) : Outcome S Value → Nat → Prop
  | typeError : prepare ops h r = some (.typeError,t) → Executes ops h r (.typeError,t) 0
  | thrown : prepare ops h r = some (.throwValue e,t) → Executes ops h r (.throwValue e,t) 0
  | readError : prepare ops h r = some (.normal p,t) →
      Visits ops p t 0 [] (.typeError,u) n → Executes ops h r (.typeError,u) n
  | readThrown : prepare ops h r = some (.normal p,t) →
      Visits ops p t 0 [] (.throwValue e,u) n → Executes ops h r (.throwValue e,u) n
  | ordered : prepare ops h r = some (.normal p,t) →
      Visits ops p t 0 [] (.normal vs,u) n → Ordered p.key vs result →
      ArrayRange.Steps ops.range u (script p result) out →
      Executes ops h r (Outcome.map (fun _ => .object p.target) out) n

variable {ops : Ops S} {h t u : Heap S} {r : Request} {work fuel other : Nat}
  {vs result : List Value} {p : Plan} {out alt : Outcome S Value} {v : Value}

theorem invoke_iff : invoke ops h r fuel = some out ↔
    ∃ work, Executes ops h r out work ∧ work ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨⟨setup,t⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    cases setup with
    | typeError => cases rest; exact ⟨0,.typeError start,Nat.zero_le _⟩
    | throwValue => cases rest; exact ⟨0,.thrown start,Nat.zero_le _⟩
    | normal p =>
      obtain ⟨⟨observed,u⟩,reads,tail⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨cost,steps,room⟩ := scan_iff.mp reads
      cases observed with
      | typeError => cases tail; exact ⟨cost,.readError start steps,room⟩
      | throwValue => cases tail; exact ⟨cost,.readThrown start steps,room⟩
      | normal vs =>
        obtain ⟨result,sort,written⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨writes,performed,equal⟩ := Assign.bind_some_iff.mp written
        cases equal
        exact ⟨cost,.ordered start steps (sorted_iff.mp sort)
          (ArrayRange.perform_iff.mp performed),room⟩
  · rintro ⟨cost,ran,room⟩
    cases ran with
    | typeError start | thrown start => rw [invoke,start]; rfl
    | readError start steps | readThrown start steps =>
      rw [invoke,start]
      dsimp only [Bind.bind,Option.bind,Outcome.bind]
      rw [steps.run room]
    | ordered start steps chosen writes =>
      rw [invoke,start]
      dsimp only [Bind.bind,Option.bind,Outcome.bind]
      rw [steps.run room]
      dsimp only [Option.bind,Outcome.bind]
      rw [sorted_iff.mpr chosen]
      dsimp only [Option.bind]
      rw [writes.result]
      rfl

theorem Executes.deterministic (a : Executes ops h r out work)
    (b : Executes ops h r alt other) : out = alt :=
  Option.some.inj ((invoke_iff.mpr ⟨_,a,Nat.le_add_right _ other⟩).symm.trans
    (invoke_iff.mpr ⟨_,b,Nat.le_add_left _ work⟩))

theorem normal_result (ran : Executes ops h r (.normal v,t) work) :
    ∃ plan start middle values ordered,
      prepare ops h r = some (.normal plan,start) ∧
      Visits ops plan start 0 [] (.normal values,middle) plan.length ∧
      Ordered plan.key values ordered ∧ ordered.Perm values ∧
      ArrayRange.Steps ops.range middle (script plan ordered) (.normal (),t) ∧
      (script plan ordered).length = plan.length ∧ work = plan.length ∧
      v = .object plan.target := by
  generalize eq : (Completion.normal v,t) = finish at ran
  cases ran with
  | typeError | thrown | readError | readThrown => cases eq
  | @ordered _ _ _ _ n _ tr ready reads stable writes =>
    have len := normal_count reads
    rw [Nat.sub_zero] at len
    rw [len] at reads ⊢
    obtain ⟨reply,final⟩ := tr
    cases reply with
    | typeError | throwValue => cases eq
    | normal token =>
      cases token
      cases eq
      exact ⟨_,_,_,_,_,ready,reads,stable,stable.perm,writes,action_count reads stable,rfl,rfl⟩

theorem failed_write {tr : Outcome S Unit}
    (ready : prepare ops h r = some (.normal p,t))
    (read : Visits ops p t 0 [] (.normal vs,u) work)
    (chosen : Ordered p.key vs result)
    (writes : ArrayRange.Steps ops.range u (script p result) tr)
    (failed : tr.1 ≠ .normal ()) :
    Executes ops h r (Outcome.map (fun _ => .object p.target) tr) work ∧
    ∃ before a after prior,
      script p result = before ++ a :: after ∧
      ArrayRange.Steps ops.range u before (.normal (),prior) ∧
      ArrayRange.Action.perform ops.range prior a = some tr :=
  ⟨.ordered ready read chosen writes,writes.committed failed⟩

theorem every_budget (ok : invoke ops h r fuel = some out)
    (enough : fuel ≤ other) : invoke ops h r other = some out := by
  obtain ⟨cost,ran,room⟩ := invoke_iff.mp ok
  exact invoke_iff.mpr ⟨cost,ran,Nat.le_trans room enough⟩

end JsProof.Objects.ArraySort
