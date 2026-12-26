
import Test262AsyncGenExec
import Test262AsyncGenParse

/- Kernel-facing contract for the complete effective Test262 script.
   The verification budget is absent from the accepted judgement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen

inductive Quiesces (p : Program) : World → World → Prop where
  | idle {s} : s.tasks.queue = [] → Quiesces p s s
  | next {s t u j js} : s.tasks.queue = j :: js →
      handle p { s with tasks := { s.tasks with queue := js } } j = some t →
      Quiesces p t u → Quiesces p s u

theorem drain_idle (p : Program) {s : World} (q : s.tasks.queue = []) (n : Nat) :
    drain p s n = some s := by
  cases n <;> rw [drain,q] <;> rfl

theorem drain_next (p : Program) {s : World} {j js} (q : s.tasks.queue = j :: js) (n : Nat) :
    drain p s (n+1) =
      (handle p { s with tasks := { s.tasks with queue := js } } j >>= fun t => drain p t n) := by
  rw [drain,step,q]
  rfl

theorem drain_sound {p : Program} {s u : World} {n : Nat} (h : drain p s n = some u) :
    Quiesces p s u := by
  induction n generalizing s with
  | zero =>
    cases q : s.tasks.queue with
    | nil => rw [drain_idle p q] at h; cases h; exact .idle q
    | cons j js => rw [drain,q] at h; cases h
  | succ n ih =>
    cases q : s.tasks.queue with
    | nil => rw [drain_idle p q] at h; cases h; exact .idle q
    | cons j js =>
      rw [drain_next p q] at h
      cases job : handle p { s with tasks := { s.tasks with queue := js } } j with
      | none => rw [job] at h; cases h
      | some t => rw [job] at h; exact .next q job (ih h)

theorem Quiesces.replay {p : Program} {s u : World} (h : Quiesces p s u) :
    ∃ n, ∀ extra, drain p s (n+extra) = some u := by
  induction h with
  | idle q => exact ⟨0,fun _ => drain_idle p q _⟩
  | next q job _ ih =>
    obtain ⟨n,replay⟩ := ih
    refine ⟨n+1,fun extra => ?_⟩
    rw [Nat.succ_add,drain_next p q,job]
    exact replay extra

theorem Quiesces.deterministic {p : Program} {s u v : World} (a : Quiesces p s u)
    (b : Quiesces p s v) : u = v := by
  obtain ⟨n,x⟩ := a.replay
  obtain ⟨m,y⟩ := b.replay
  exact Option.some.inj ((x m).symm.trans (by rw [Nat.add_comm]; exact y n))

def Accepted (s : World) : Prop :=
  s.phase = .completed ∧ s.tasks.queue = [] ∧ s.requests = [] ∧
    s.stream.stopped = true ∧ Async.Accepted .normal s.observed

theorem World.verdict_iff (s : World) : s.verdict = .complete ↔ Accepted s := by
  unfold verdict
  constructor
  · intro h
    split at h
    next cond =>
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.isEmpty_iff] at cond
      exact ⟨cond.1.1.2,cond.1.2,cond.2,cond.1.1.1,(Async.verdict_iff _ _).mp h⟩
    next => cases h
  · rintro ⟨done,q,req,stopped,host⟩
    rw [done,q,req,stopped]
    exact (Async.verdict_iff _ _).mpr host

theorem Accepted.reported {s : World} (ok : Accepted s) :
    s.tasks.unhandled = [] ∧ s.host.checks = true ∧
    ∃ v, s.host.reports = [v] ∧ v.truth = false :=
  ok.2.2.2.2.2.2

def Program.Passes (p : Program) : Prop :=
  ∃ s t, launch p = some s ∧ Quiesces p s t ∧ Accepted t

theorem Program.sound {p : Program} {n t} (run : p.run n = some t) :
    ∃ s, launch p = some s ∧ Quiesces p s t := by
  unfold Program.run at run
  cases h : launch p with
  | none => rw [h] at run; cases run
  | some s => rw [h] at run; exact ⟨s,rfl,drain_sound run⟩

theorem Program.checked {p : Program} (ok : p.check = true) : p.Passes := by
  unfold check at ok
  cases h : p.run 128 with
  | none => rw [h] at ok; cases ok
  | some t =>
    rw [h] at ok
    obtain ⟨s,init,steps⟩ := Program.sound h
    exact ⟨s,t,init,steps,t.verdict_iff.mp (of_decide_eq_true ok)⟩

theorem Program.refute {p : Program} {n t} (run : p.run n = some t)
    (bad : t.verdict ≠ .complete) : ¬ p.Passes := by
  rintro ⟨s,u,start,steps,ok⟩
  obtain ⟨r,h,history⟩ := Program.sound run
  rw [start] at h
  cases h
  cases history.deterministic steps
  exact bad (t.verdict_iff.mpr ok)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) := ⟨ts,p,lexedWith lexAll bind comment tokenized strict,
      parsed,Program.checked checked⟩

end JsProof.Test262.AsyncGen
