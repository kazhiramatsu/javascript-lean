import FlowLinearTicks
import FlowLinearLaunchCheck

/-!
Allow a finite cut in any context-dependent launch and drain. A cut
is observable independently of the budget and final checks. If the
checked execution exists, its handoff state and selected processor
are forced and its remaining jobs are exactly the suffix at the cut.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs.Launch

variable {S C J : Type}

def steps (m : Processor S J) : Nat → Flow.Linear.Code S Unit
  | 0 => .done ()
  | n+1 => .read fun s => match m.fifo.queue s with
    | [] => .blocked "dequeue beyond end"
    | j :: _ => .write (m.fifo.pop s) ((m.handle j).bind fun _ => steps m n)

def pause (op : Flow.Linear.Code S C) (proc : C → Processor S J) (n : Nat) : Task S C J (C × S) :=
  (embed op).bind fun c => .read fun first =>
    (embed (steps (proc c) n)).bind fun _ => .done (c,first)

def Cut (op : Flow.Linear.Code S C) (proc : C → Processor S J)
    (s : S) (c : C) (first : S) (n : Nat) (t : S) : Prop :=
  Flow.VM.Trace (expand proc) (Flow.VM.start (pause op proc n) s)
    (Flow.VM.start (.done (c,first)) t)

variable {op : Flow.Linear.Code S C} {proc : C → Processor S J}
  {limit : C → S → Nat} {checks : Checks C S J} {s t first u v : S}
  {c d : C} {n : Nat} {jobs : List J}

theorem steps_iff {m : Processor S J} :
    Flow.Linear.effect (steps m n) s = some ((),t) ↔ Prefix m s n t := by
  induction n generalizing s with
  | zero =>
    rw [prefix_zero]
    constructor <;> intro h <;> cases h <;> rfl
  | succ n ih =>
    rw [prefix_succ,steps,Flow.Linear.effect,Reactions.Engine.step]
    cases m.fifo.queue s with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_,h,_⟩; cases h
    | cons j tail =>
      dsimp only
      rw [Flow.Linear.effect,← Flow.Linear.runs_iff,Flow.Linear.joined]
      constructor
      · rintro ⟨⟨⟩,u,h,k⟩
        exact ⟨u,(m.job ..).mp h,ih.mp (Flow.Linear.runs_iff.mp k)⟩
      · rintro ⟨u,h,k⟩
        exact ⟨(),u,(m.job ..).mpr h,Flow.Linear.runs_iff.mpr (ih.mpr k)⟩

theorem cut_iff : Cut op proc s c first n t ↔
    Flow.Linear.effect op s = some (c,first) ∧ Prefix (proc c) first n t := by
  rw [Cut,Flow.VM.execution_iff,pause,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,x,h,k⟩
    obtain ⟨⟨⟩,w,run,done⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp k)
    obtain ⟨eq,rfl⟩ := Flow.Runs.done_iff.mp done
    cases eq
    exact ⟨embed_iff.mp h,steps_iff.mp (embed_iff.mp run)⟩
  · rintro ⟨ready,soFar⟩
    exact ⟨c,first,embed_iff.mpr ready,.read (Flow.Runs.bind_iff.mpr
      ⟨(),t,embed_iff.mpr (steps_iff.mpr soFar),.done⟩)⟩

theorem Cut.suffix (before : Cut op proc s c first n v)
    (full : Checked op proc limit checks s d u jobs t) :
    c = d ∧ first = u ∧ n ≤ jobs.length ∧ Reactions.Runs (proc c).fifo v (jobs.drop n) t := by
  obtain ⟨a,b⟩ := cut_iff.mp before
  obtain ⟨x,y,_⟩ := trace_iff.mp (checked_iff.mp full).1
  cases Option.some.inj (a.symm.trans x)
  exact ⟨rfl,rfl,b.suffix y⟩

theorem Checked.has_cut (full : Checked op proc limit checks s c first jobs t) :
    (∃ v, Cut op proc s c first n v) ↔ n ≤ jobs.length := by
  obtain ⟨start,run,_⟩ := trace_iff.mp (checked_iff.mp full).1
  constructor
  · rintro ⟨_,cut⟩; exact (cut.suffix full).2.2.1
  · intro le
    obtain ⟨v,endAt⟩ := (splittable run).mpr le
    exact ⟨v,cut_iff.mpr ⟨start,endAt⟩⟩

end JsProof.Test262.LinearJobs.Launch
