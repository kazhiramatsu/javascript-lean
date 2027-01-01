import FlowArgumentCallsState

/-! All assertions inspect the same arguments object. A failure
    stops the body before the increment. It is a result, since the
    async observer still has to receive the rejection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open Objects
open ArgumentCalls (checked counter)

def probe (o : Objects.Object) (c : Check) : Code Bool :=
  .read fun _ =>
    if c.key.allowed then .read fun _ =>
      match ArgumentCalls.read o c.key with
      | none => .done false
      | some v => .done (Properties.same v c.expected)
    else .done false

def checkList (o : Objects.Object) : List Check → Code Bool
  | [] => .done true
  | x :: xs => (probe o x).bind fun ok => if ok then checkList o xs else .done false

def inspect (xs : List V) (checks : List Check) : Code Bool :=
  .read fun _ => if decide (xs.length ≤ Arrays.maxLength) then
    checkList (Arguments.visible 0 xs) checks else .done false

def body (xs : List V) (checks : List Check) : Code Bool :=
  (inspect xs checks).bind fun ok =>
    if ok then .read fun s => .write {s with count := s.count + 1} (.done true)
    else .done false

theorem probe_exact (o : Objects.Object) (c : Check) :
    Read (probe o c) (some (c.ok o)) := by
  intro s a t
  unfold probe Check.ok
  rw [Runs.read_iff]
  cases c.key.allowed
  · exact Read.done
  · rw [ite_eq_left rfl,Runs.read_iff]
    cases ArgumentCalls.read o c.key <;> exact Read.done

theorem checkList_exact (o : Objects.Object) (checks : List Check) :
    Read (checkList o checks) (some (checks.all (Check.ok o))) := by
  induction checks with
  | nil => exact Read.done
  | cons x xs ih =>
    intro s a t
    rw [checkList,List.all_cons,Read.follow (probe_exact _ _)]
    cases x.ok o
    · constructor
      · rintro ⟨v,eq,h⟩; cases eq; exact Read.done.mp h
      · exact fun h => ⟨false,rfl,Read.done.mpr h⟩
    · constructor
      · rintro ⟨v,eq,h⟩; cases eq; exact ih.mp h
      · exact fun h => ⟨true,rfl,ih.mpr h⟩

theorem inspect_exact (xs : List V) (checks : List Check) :
    Read (inspect xs checks) (some (checked xs checks)) := by
  intro s a t
  unfold inspect checked
  rw [Runs.read_iff]
  cases decide (xs.length ≤ Arrays.maxLength)
  · exact Read.done
  · exact checkList_exact _ _

variable {s t : State} {ok : Bool} {xs : List V} {checks : List Check}

theorem body_iff :
    Runs machine (body xs checks) s ok t ↔ checked xs checks = ok ∧
      t = {s with count := counter s.count ok} := by
  rw [body,Read.follow (inspect_exact _ _)]
  constructor
  · rintro ⟨v,eq,run⟩
    cases v with
    | false =>
      change Runs _ (.done false) _ _ _ at run
      cases run
      exact ⟨Option.some.inj eq,rfl⟩
    | true =>
      rw [ite_eq_left rfl,Runs.read_iff,Runs.write_iff] at run
      cases run
      exact ⟨Option.some.inj eq,rfl⟩
  · rintro ⟨eq,rfl⟩
    exact ⟨ok,congrArg some eq,by cases ok; exact .done; exact .read (.write .done)⟩

theorem body_pass :
    Runs machine (body xs checks) s true t ↔ ArgumentCalls.Checked xs checks ∧
      t = {s with count := s.count + 1} := by
  rw [body_iff,ArgumentCalls.checked_iff]
  rfl

theorem body_failed (run : Runs machine (body xs checks) s false t) :
    t = s ∧ ¬ ArgumentCalls.Checked xs checks := by
  obtain ⟨eq,unchanged⟩ := body_iff.mp run
  exact ⟨unchanged,fun h => Bool.false_ne_true (eq.symm.trans (ArgumentCalls.checked_iff.mpr h))⟩

end JsProof.Test262.ArgumentCallsComposition
