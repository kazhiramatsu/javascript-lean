import Test262AsyncParamsBind

/-!
Postconditions for arbitrary parameters and arguments. A failed
initializer consumes its own input, keeps earlier writes and leaves
the remaining parameter suffix untouched.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams

def Attempt.binding (a : Attempt) : Option (String × Async.Value) :=
  match a.answer with
  | .ok v => some (a.name,v)
  | .error _ => none

def Attempt.raised (a : Attempt) : Option Fault :=
  match a.answer with
  | .error e => some e
  | .ok _ => none

def pairs : List Param → List Async.Value → List (String × Option Async.Value)
  | [],_ => []
  | p::ps,vs => (p.name,vs.head?) :: pairs ps vs.tail

def Attempt.pair (a : Attempt) := (a.name,a.actual)

variable {g : Globals} {names : List String} {w : World} {ps : List Param}
  {vs : List Async.Value} {out : Binding}

theorem Instantiates.paired (h : Instantiates g names w ps vs out) :
    ∃ tail, pairs ps vs = out.history.map Attempt.pair ++ tail ∧
      (out.fault = none → tail = []) := by
  induction h with
  | done => exact ⟨[],rfl,fun _ => rfl⟩
  | failed eq _ =>
    cases eq
    exact ⟨_,rfl,by intro bad; cases bad⟩
  | next eq _ _ ih =>
    cases eq
    obtain ⟨tail,steps,full⟩ := ih
    refine ⟨tail,?_,full⟩
    rw [pairs,steps]
    rfl

theorem Instantiates.written (h : Instantiates g names w ps vs out) :
    out.world.writes = w.writes ++ out.history.filterMap Attempt.increment := by
  induction h with
  | done => exact (List.append_nil _).symm
  | @failed _ _ _ _ a _ _ _ =>
    change _ ++ a.increment.toList = _ ++ [a].filterMap Attempt.increment
    rw [List.filterMap_cons]
    cases a.increment <;> rfl
  | @next _ _ _ _ a _ _ _ _ _ ih =>
    rw [Binding.prepend]
    dsimp only
    rw [ih,List.filterMap_cons]
    dsimp only [World.bind,World.after]
    rw [List.append_assoc]
    cases a.increment <;> rfl

theorem Instantiates.assigned (h : Instantiates g names w ps vs out) :
    out.world.assigned = (out.history.filterMap Attempt.binding).reverse ++ w.assigned := by
  induction h with
  | done => rfl
  | failed _ err =>
    dsimp only [World.after]
    rw [List.filterMap_cons,Attempt.binding,err]
    rfl
  | next eq pass _ ih =>
    cases eq
    dsimp only [Binding.prepend]
    rw [ih,List.filterMap_cons,Attempt.binding,pass]
    dsimp only
    rw [List.reverse_cons,List.append_assoc]
    rfl

theorem Instantiates.faults (h : Instantiates g names w ps vs out) :
    out.history.filterMap Attempt.raised = out.fault.toList := by
  induction h with
  | done => rfl
  | failed _ err =>
    dsimp only
    rw [List.filterMap_cons,Attempt.raised,err]
    rfl
  | next _ pass _ ih =>
    dsimp only [Binding.prepend]
    rw [List.filterMap_cons,Attempt.raised,pass]
    exact ih

theorem Instantiates.stopped {e : Fault} (h : Instantiates g names w ps vs out)
    (bad : out.fault = some e) :
    ∃ before last, out.history = before ++ [last] ∧ last.answer = .error e := by
  induction h with
  | done => cases bad
  | failed _ err => cases bad; exact ⟨[],_,rfl,err⟩
  | next _ _ _ ih =>
    obtain ⟨prior,last,steps,err⟩ := ih bad
    dsimp only [Binding.prepend]
    rw [steps]
    exact ⟨_::prior,last,rfl,err⟩

theorem Instantiates.size (h : Instantiates g names w ps vs out) :
    out.world.writes.length ≤ w.writes.length + ps.length := by
  induction h with
  | done => exact Nat.le_refl _
  | @failed _ _ _ _ a _ _ _ =>
    dsimp only [World.after]
    rw [List.length_append,List.length_cons]
    apply Nat.add_le_add_left
    cases a.increment with
    | none => exact Nat.zero_le _
    | some => exact Nat.succ_le_succ (Nat.zero_le _)
  | @next _ _ _ _ a _ _ _ _ _ ih =>
    dsimp only [Binding.prepend]
    apply Nat.le_trans ih
    dsimp only [World.bind,World.after]
    rw [List.length_append,List.length_cons,Nat.add_assoc,
      Nat.add_comm a.increment.toList.length]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    cases a.increment with
    | none => exact Nat.zero_le _
    | some => exact Nat.le_refl _

theorem Instantiates.precise (h : Instantiates g names {} ps vs out)
    (bound : ps.length ≤ 2^53) (x : String) :
    hits x out.world.writes ≤ 2^53 := by
  have size := h.size
  change out.world.writes.length ≤ 0 + ps.length at size
  rw [Nat.zero_add] at size
  exact Nat.le_trans (hits_le _ _) (Nat.le_trans size bound)

end JsProof.Test262.AsyncParams
