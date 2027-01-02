import PackageRenameState

/-!
All prefixes of execution match in both directions. From an empty starting
history even the names of calls completed before an exception must be in
the table. The machine makes no host calls and needs no fuel hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

variable {names : Table} {p q : Program} {f g : Function}
  {s s' t t' : State} {tr tr' : History} {out : Completion}

theorem path (link : Links names p q) (aligned : States names s t) (moves : Path p s s') :
    ∃ t', Path q t t' ∧ States names s' t' := by
  induction moves generalizing t with
  | refl => exact ⟨_, .refl, aligned⟩
  | more h _ ih =>
    obtain ⟨_, move, next⟩ := step link aligned h
    obtain ⟨_, rest, last⟩ := ih next
    exact ⟨_, .more move rest, last⟩

theorem path_back (link : Links names p q) (aligned : States names s t) (moves : Path q t t') :
    ∃ s', Path p s s' ∧ States names s' t' := by
  induction moves generalizing s with
  | refl => exact ⟨_, .refl, aligned⟩
  | more h _ ih =>
    obtain ⟨_, move, next⟩ := step_back link aligned h
    obtain ⟨_, rest, last⟩ := ih next
    exact ⟨_, .more move rest, last⟩

theorem exec (link : Links names p q) (aligned : States names s t) (run : Exec p s out tr) :
    Exec q t out (history names tr) := by
  obtain ⟨_, moves, last⟩ := path link aligned run
  cases last with
  | resume stack => cases stack; exact moves

theorem exec_back (link : Links names p q) (aligned : States names s t) (run : Exec q t out tr') :
    ∃ h, Exec p s out h ∧ tr' = history names h := by
  obtain ⟨_, moves, last⟩ := path_back link aligned run
  cases last with
  | resume stack => cases stack; exact ⟨_, moves, rfl⟩

theorem completions (link : Links names p q) (aligned : States names s t) (out : Completion) :
    (∃ calls, Exec p s out calls) ↔ ∃ calls, Exec q t out calls := by
  constructor
  · rintro ⟨_, source⟩
    exact ⟨_, exec link aligned source⟩
  · rintro ⟨_, target⟩
    obtain ⟨_, source, _⟩ := exec_back link aligned target
    exact ⟨_, source⟩

/-- Every recorded call has an actual table entry. The same argument values
are recorded at exactly the same indices, including repeated calls. -/
inductive Calls (names : Table) : History → History → Prop where
  | nil : Calls names [] []
  | cons : names.lookup x = some y → Calls names xs ys →
      Calls names (⟨x,vs⟩ :: xs) (⟨y,vs⟩ :: ys)

theorem Calls.mapped (record : Calls names tr tr') : tr' = history names tr := by
  induction record with
  | nil => rfl
  | @cons x y tr tr' vs row _ ih =>
    change _ = Invocation.mk ((names.lookup x).getD x) vs :: history names tr
    rw [row, ih]
    rfl

private theorem addCall (fn : Functions names f g) (args : Args)
    (prior : Calls names tr (history names tr)) :
    Calls names (⟨f.name,args⟩ :: tr) (history names (⟨f.name,args⟩ :: tr)) := by
  change Calls names _ (Invocation.mk ((names.lookup f.name).getD f.name) args :: history names tr)
  rw [fn.name]
  exact .cons fn.name prior

private theorem record_step (link : Links names p q) (aligned : States names s t)
    (prior : Calls names s.history (history names s.history)) (move : Step p s s') :
    Calls names s'.history (history names s'.history) := by
  cases move <;> try exact prior
  · rename_i x f ρ i k tr found
    cases aligned with
    | eval expr _ _ =>
      cases expr with
      | call row _ =>
        obtain ⟨_, _, left, _, fn⟩ := link row
        cases Option.some.inj (left.symm.trans found)
        exact addCall fn [] prior
  · cases aligned with
    | resume stack =>
      cases stack with
      | cons frame _ =>
        cases frame with
        | arg fn _ _ => exact addCall fn _ prior

theorem record_path (link : Links names p q) (aligned : States names s t)
    (prior : Calls names s.history t.history) (moves : Path p s s') :
    Calls names s'.history (history names s'.history) := by
  rw [aligned.histories] at prior
  induction moves generalizing t with
  | refl => exact prior
  | more move _ ih =>
    obtain ⟨_, _, next⟩ := step link aligned move
    exact ih next (record_step link aligned prior move)

theorem recorded (link : Links names p q) (fn : Functions names f g) {args : Args}
    (run : Exec p (start f args) out tr) : Calls names tr (history names tr) :=
  record_path link (begun fn args) .nil run

theorem executions (link : Links names p q) (fn : Functions names f g)
    (args : Args) (out : Completion) (calls : History) :
    Exec q (start g args) out calls ↔
      ∃ h, Exec p (start f args) out h ∧ Calls names h calls := by
  constructor
  · intro target
    obtain ⟨_, source, rfl⟩ := exec_back link (begun fn args) target
    exact ⟨_, source, recorded link fn source⟩
  · rintro ⟨_, source, rel⟩
    rw [rel.mapped]
    exact exec link (begun fn args) source

def attempt (names : Table) : Attempt → Attempt
  | .done c calls => .done c (history names calls)
  | .stuck => .stuck
  | .exhausted => .exhausted

private theorem stops (aligned : States names s t) (fallback : Attempt) :
    stop t (attempt names fallback) = attempt names (stop s fallback) := by
  cases aligned with
  | eval => rfl
  | resume stack => cases stack <;> rfl

/-- Exact agreement at the same fuel includes exhaustion and stuck states.
It does not assert that a particular program terminates. -/
theorem budgets (link : Links names p q) (aligned : States names s t) (fuel : Nat) :
    run q fuel t = attempt names (run p fuel s) := by
  induction fuel generalizing s t with
  | zero => exact stops aligned .exhausted
  | succ n ih =>
    have agree := ticks link aligned
    rw [run, run]
    cases a : tick p s <;> cases b : tick q t <;> rw [a,b] at agree <;> cases agree
    · exact stops aligned .stuck
    · exact ih (by assumption)

end JsProof.PackageRename
