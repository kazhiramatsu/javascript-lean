import ObjectArrayRangeTrace

/-! The interpreter refuses a schedule beyond its work budget. The
independent execution relation has no budget parameter. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayRange

variable {S : Type}

def invoke (ops : Ops S) (h : Heap S) (r : Request) (budget : Nat) :
    Option (Outcome S Value) :=
  (prepare ops h r).bind fun out =>
    Outcome.bind out fun p t =>
      if p.work ≤ budget then (perform ops t p.script).map (Outcome.map fun _ => p.answer)
      else none

inductive Executes (ops : Ops S) (h : Heap S) (r : Request) : Outcome S Value → Nat → Prop where
  | typeError : prepare ops h r = some (.typeError,t) → Executes ops h r (.typeError,t) 0
  | thrown : prepare ops h r = some (.throwValue e,t) → Executes ops h r (.throwValue e,t) 0
  | ready : prepare ops h r = some (.normal p,t) → Steps ops t p.script out →
      Executes ops h r (Outcome.map (fun _ => p.answer) out) p.script.length

variable {ops : Ops S} {h t : Heap S} {r : Request} {p : Plan}
  {out other : Outcome S Value} {budget work amount : Nat}

theorem invoke_iff : invoke ops h r budget = some out ↔
    ∃ n, Executes ops h r out n ∧ n ≤ budget := by
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases tail; exact ⟨0,.typeError ready,Nat.zero_le _⟩
    | throwValue => cases tail; exact ⟨0,.thrown ready,Nat.zero_le _⟩
    | normal p =>
      dsimp only [Outcome.bind] at tail
      split at tail
      · next room =>
        obtain ⟨tr,done,rfl⟩ := Assign.map_some tail
        exact ⟨_,.ready ready (perform_iff.mp done),(work_exact p).symm ▸ room⟩
      · cases tail
  · rintro ⟨n,steps,enough⟩
    cases steps with
    | typeError ready | thrown ready => rw [invoke,ready]; rfl
    | ready ready done =>
      rw [invoke,ready]
      rw [work_exact] at enough
      dsimp only [Option.bind,Outcome.bind]
      rw [ite_eq_left enough,done.result]
      rfl

theorem Executes.deterministic (a : Executes ops h r out work)
    (b : Executes ops h r other amount) : out = other :=
  Option.some.inj ((invoke_iff.mpr ⟨work,a,Nat.le_add_right _ amount⟩).symm.trans
    (invoke_iff.mpr ⟨amount,b,Nat.le_add_left _ work⟩))

theorem refusal (ready : prepare ops h r = some (.normal p,t))
    (large : budget < p.script.length) : invoke ops h r budget = none := by
  rw [invoke,ready]
  rw [work_exact] at large
  exact ite_eq_right (Nat.not_le_of_lt large)

theorem success {v : Value} (done : Executes ops h r (.normal v,t) work) :
    ∃ plan start, prepare ops h r = some (.normal plan,start) ∧
      v = plan.answer ∧ Steps ops start plan.script (.normal (),t) ∧ plan.script.length = work := by
  generalize eq : (Objects.Completion.normal v,t) = out at done
  cases done with
  | typeError | thrown => cases eq
  | @ready before p tr ready steps =>
    obtain ⟨result,after⟩ := tr
    cases result with
    | normal token => cases token; cases eq; exact ⟨p,before,ready,rfl,steps,rfl⟩
    | _ => cases eq

end JsProof.Objects.ArrayRange
