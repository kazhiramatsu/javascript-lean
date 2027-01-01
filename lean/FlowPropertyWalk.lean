import FlowPropertyStep

/-!
Greedy anchored matching without captures. An unsuccessful attempt
stops on the rejected input. A successful run leaves no unread units.
One iteration consumes at least one unit, so text length suffices as
fuel even if a supplementary character consumes two.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.RegExp.Property.FlowMatch
open Values Flow Flow.Linear
variable {a : Atom} {s t r : Text}

def next (a : Atom) (k : Code Text Bool) : Code Text Bool :=
  (step a).bind fun taken => if taken then k else .done false

theorem next_iff {k} : Runs machine (next a k) s true t ↔
    ∃ mid, Consume a s mid ∧ Runs machine k mid true t := by
  rw [next,Runs.bind_iff]
  constructor
  · rintro ⟨_ | _,u,op,tail⟩
    · cases (Runs.done_iff.mp tail).1
    · exact ⟨_,step_iff.mp op,tail⟩
  · rintro ⟨_,head,tail⟩
    exact ⟨true,_,step_iff.mpr head,tail⟩

def star (a : Atom) : Nat → Code Text Bool
  | 0 => .read fun input => .done input.isEmpty
  | n+1 => .read fun input => if input.isEmpty then .done true else next a (star a n)

theorem star_iff {n : Nat} (enough : s.length ≤ n) :
    Runs machine (star a n) s true t ↔ Repeat a s ∧ t = [] := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil =>
      rw [star,Runs.read_iff,Runs.done_iff]
      exact ⟨fun h => ⟨.stop,h.2.symm⟩,fun h => ⟨rfl,h.2.symm⟩⟩
    | cons => cases enough
  | succ n ih =>
    cases s with
    | nil =>
      rw [star,Runs.read_iff]
      change Runs machine (.done true) [] true t ↔ _
      rw [Runs.done_iff]
      exact ⟨fun h => ⟨.stop,h.2.symm⟩,fun h => ⟨rfl,h.2.symm⟩⟩
    | cons u us =>
      rw [star,Runs.read_iff]
      change Runs machine (next a (star a n)) (u::us) true t ↔ _
      rw [next_iff]
      constructor
      · rintro ⟨_,step,tail⟩
        obtain ⟨rep,last⟩ := (ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le step.advances enough))).mp tail
        exact ⟨.more step rep,last⟩
      · rintro ⟨rep,last⟩
        cases rep with
        | more step tail =>
          exact ⟨_,step,(ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le step.advances enough))).mpr
            ⟨tail,last⟩⟩

def plus (a : Atom) : Code Text Bool :=
  .read fun input => next a (star a input.length)

theorem matches_iff :
    Runs machine (plus a) s true t ↔ Matches a s ∧ t = [] := by
  rw [plus,Runs.read_iff,next_iff]
  constructor
  · rintro ⟨_,head,tail⟩
    obtain ⟨rep,last⟩ := (star_iff (Nat.le_of_lt head.advances)).mp tail
    exact ⟨⟨_,head,rep⟩,last⟩
  · rintro ⟨⟨_,head,tail⟩,last⟩
    exact ⟨_,head,(star_iff (Nat.le_of_lt head.advances)).mpr ⟨tail,last⟩⟩

theorem trace_iff :
    VM.Trace expansion (VM.start (plus a) s) (VM.start (.done true) []) ↔ Matches a s := by
  rw [VM.execution_iff,matches_iff,and_iff_left rfl]

theorem next_total {k : Code Text Bool} (tail : ∀ u, ∃ b v, Runs machine k u b v) :
    ∃ b v, Runs machine (next a k) s b v := by
  cases h : advance a s with
  | none =>
    have miss : Runs machine (step a) s false s := by rw [runs_iff,step,effect,h]; rfl
    exact ⟨false,s,miss.bind .done⟩
  | some t =>
    obtain ⟨b,v,ok⟩ := tail t
    exact ⟨b,v,(step_iff.mpr (advance_iff.mp h)).bind ok⟩

theorem star_total (n : Nat) (input : Text) : ∃ b v, Runs machine (star a n) input b v := by
  induction n generalizing input with
  | zero => rw [star]; exact ⟨_,_,.read .done⟩
  | succ n ih =>
    cases input with
    | nil => exact ⟨true,[],.read .done⟩
    | cons u us =>
      obtain ⟨b,v,ok⟩ := next_total (a := a) (s := u::us) ih
      exact ⟨b,v,.read ok⟩

theorem total (input : Text) : ∃ b v, Runs machine (plus a) input b v := by
  obtain ⟨b,v,ok⟩ := next_total (a := a) (s := input) (star_total (a := a) input.length)
  exact ⟨b,v,.read ok⟩

theorem misses_iff :
    (∃ rest, VM.Trace expansion (VM.start (plus a) s) (VM.start (.done false) rest)) ↔
    ¬ Matches a s := by
  constructor
  · rintro ⟨_,failed⟩ hit
    have yes := matches_iff.mpr ⟨hit,rfl⟩
    cases (Effect.Implements.unique (implements _) (VM.execution_iff.mp failed) yes).1
  · intro miss
    obtain ⟨b,t,run⟩ := total (a := a) s
    cases b with
    | false => exact ⟨_,VM.execution_iff.mpr run⟩
    | true => exact (miss (matches_iff.mp run).1).elim

end JsProof.RegExp.Property.FlowMatch
