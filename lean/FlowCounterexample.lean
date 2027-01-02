import FlowDepth
import FlowVisit
import FlowMachine

/-!
Finite counterevidence uses the operational path, including every
completed callee before a failing continuation. A denied call is a
policy violation. An unsupported operation is a boundary of the model.
Neither is a JavaScript throw, which follows ordinary continuations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

variable {W Q R A B : Type}

inductive Fault (W Q : Type) where
  | denied (request : Q) (state : W)
  | unsupported (reason : String) (state : W)

/-- The first fault, with all earlier requests justified. Preconditions
can be arbitrary propositions. No decision procedure is required. -/
inductive Fails (m : System W Q R) :
    {A : Type} → Plan W Q R A → W → Fault W Q → Prop where
  | unsupported {A : Type} {why : String} {s : W} : Fails (A := A) m (.blocked why) s (.unsupported why s)
  | read {A : Type} {k : W → Plan W Q R A} {s : W} {fault : Fault W Q} :
      Fails m (k s) s fault → Fails m (.read k) s fault
  | write {A : Type} {p : Plan W Q R A} {s t : W} {fault : Fault W Q} :
      Fails m p t fault → Fails m (.write t p) s fault
  | denied {A : Type} {q : Q} {s : W} {k : R → Plan W Q R A} :
      (¬m.permit q s) → Fails m (.request q k) s (.denied q s)
  | inside {A : Type} {q : Q} {s : W} {fault : Fault W Q} {k : R → Plan W Q R A} :
      m.permit q s → Fails m (m.expand q) s fault → Fails m (.request q k) s fault
  | after {A : Type} {q : Q} {s u : W} {r : R} {fault : Fault W Q} {k : R → Plan W Q R A} :
      m.permit q s → Runs m (m.expand q) s r u → Fails m (k r) u fault →
      Fails m (.request q k) s fault

variable {m : System W Q R} {p : Plan W Q R A} {s t u : W} {q : Q} {a : A}
  {reason : String} {fault : Fault W Q} {post : Post W A}

theorem Fails.no_run (bad : Fails m p s fault) : ¬ Runs m p s a t := by
  intro ran
  induction bad generalizing t with
  | unsupported => cases ran
  | read _ ih => exact ih (Runs.read_iff.mp ran)
  | write _ ih => exact ih (Runs.write_iff.mp ran)
  | denied refuse => exact refuse (Runs.request_iff.mp ran).1
  | inside _ _ ih =>
    obtain ⟨_,_,_,first,_⟩ := Runs.request_iff.mp ran
    exact ih first
  | after _ left _ ih =>
    obtain ⟨_,_,_,right,rest⟩ := Runs.request_iff.mp ran
    obtain ⟨rfl,rfl⟩ := left.deterministic right
    exact ih rest

theorem Fails.refute (bad : Fails m p s fault) : ¬ wp m p post s :=
  fun ⟨_,_,ran,_⟩ => bad.no_run ran

theorem Fails.reject (bad : Fails m p s fault) (k : Nat) : ¬ check m k p post s :=
  fun accepted => bad.refute (sound accepted)

theorem Fails.unique {other : Fault W Q} (bad : Fails m p s fault)
    (also : Fails m p s other) : fault = other := by
  induction bad with
  | unsupported => cases also; rfl
  | read _ ih => cases also with | read tail => exact ih tail
  | write _ ih => cases also with | write tail => exact ih tail
  | denied no =>
    cases also with
    | denied => rfl
    | inside ok _ | after ok _ _ => exact absurd ok no
  | inside ok failed ih =>
    cases also with
    | denied no => exact absurd ok no
    | inside _ first => exact ih first
    | after _ ran _ => exact absurd ran failed.no_run
  | after ok ran _ ih =>
    cases also with
    | denied no => exact absurd ok no
    | inside _ failed => exact absurd ran failed.no_run
    | after _ left rest =>
      obtain ⟨rfl,rfl⟩ := ran.deterministic left
      exact ih rest

/-- A call-site witness belongs to the execution with policy erased. -/
theorem Fails.reached (bad : Fails m p s (.denied q u)) :
    Visits m.expand p s q u ∧ ¬ m.permit q u := by
  generalize tag : Fault.denied q u = f at bad
  induction bad with
  | unsupported => cases tag
  | denied no => cases tag; exact ⟨.here,no⟩
  | read _ ih => exact ⟨.read (ih tag).1,(ih tag).2⟩
  | write _ ih => exact ⟨.write (ih tag).1,(ih tag).2⟩
  | inside _ _ ih => exact ⟨.inside (ih tag).1,(ih tag).2⟩
  | after _ ran _ ih => exact ⟨.after ran.erase (ih tag).1,(ih tag).2⟩

/-- Locate the instruction, its exact world, and the stack of pending
continuations in the uninstrumented machine. -/
theorem Fails.locate (bad : Fails m p s (.unsupported reason u)) (stack : VM.Stack W Q R B A) :
    ∃ (C : Type) (k : VM.Stack W Q R B C),
      VM.Trace m.expand (.active p s stack) (.active (.blocked reason) u k) := by
  generalize tag : Fault.unsupported reason u = f at bad
  induction bad with
  | unsupported => cases tag; exact ⟨_,stack,.refl⟩
  | denied => cases tag
  | read _ ih | write _ ih =>
    obtain ⟨_,k,path⟩ := ih stack tag
    exact ⟨_,k,.next rfl path⟩
  | @inside _ q s _ k _ _ ih =>
    obtain ⟨_,ending,path⟩ := ih (.push k stack) tag
    exact ⟨_,ending,.next rfl path⟩
  | after _ ran _ ih =>
    obtain ⟨_,k,path⟩ := ih stack tag
    exact ⟨_,k,.next rfl ((VM.forward ran.erase (.push _ stack)).trans (.next rfl path))⟩

theorem Fails.before {k : A → Plan W Q R B} (bad : Fails m p s fault) :
    Fails m (p.bind k) s fault := by
  induction p generalizing s with
  | done => cases bad
  | blocked => cases bad; exact .unsupported
  | read f ih => cases bad with | read body => exact .read (ih s body)
  | write _ _ ih => cases bad with | write body => exact .write (ih body)
  | request _ _ ih =>
    cases bad with
    | denied no => exact .denied no
    | inside ok body => exact .inside ok body
    | after ok ran rest => exact .after ok ran (ih _ rest)

theorem Fails.follow {k : A → Plan W Q R B} (ran : Runs m p s a t)
    (bad : Fails m (k a) t fault) : Fails m (p.bind k) s fault := by
  induction p generalizing s with
  | done => cases ran; exact bad
  | blocked => cases ran
  | read f ih => exact .read (ih s (Runs.read_iff.mp ran))
  | write _ _ ih => exact .write (ih (Runs.write_iff.mp ran))
  | request _ _ ih =>
    obtain ⟨ok,_,_,first,last⟩ := Runs.request_iff.mp ran
    exact .after ok first (ih _ last)

theorem wrong (ran : Runs m p s a t) (incorrect : ¬post a t) : ¬wp m p post s := by
  rintro ⟨_,_,other,result⟩
  obtain ⟨rfl,rfl⟩ := ran.deterministic other
  exact incorrect result

theorem diverges (spins : VM.Spins m.expand (VM.start p s)) : ¬wp m p post s :=
  fun ⟨_,_,ran,_⟩ => spins.no_result ran.erase

end JsProof.Flow.Conditions
