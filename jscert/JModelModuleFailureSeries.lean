import JModelModuleFailureTurn

/-!
Use the absolute assertion index at every split of the sequence.
An arbitrary body can fail to evaluate. For the linked Error body,
recover the exact cache and each independently settled promise from
any successful execution of the plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureSeries
open Test262 Test262.DynamicErrored
open FailureCache (Code Fault)
open FailureTurn (step step_iff world)
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine)
variable {path message : Text} {body : Option Fault} {timing : Nat → Bool}
  {base n m : Nat} {s t : Session}

def segment (path : Text) (body : Option Fault) (timing : Nat → Bool) (base : Nat) :
    Nat → Code Unit
  | 0 => .done ()
  | n+1 => (segment path body timing base n).bind fun _ => step path body (timing (base+n))

def Executes (path : Text) (body : Option Fault) (timing : Nat → Bool) (base n : Nat)
    (s t : Session) :=
  Runs machine (segment path body timing base n) (world s) () (world t)

theorem nil_iff : Executes path body timing base 0 s t ↔ s = t := by
  rw [Executes,segment,Runs.done_iff,and_iff_right rfl]
  cases s; cases t
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem last_iff : Executes path body timing base (n+1) s t ↔
    ∃ u, Executes path body timing base n s u ∧ turn path body u (timing (base+n)) = some t := by
  rw [Executes,segment,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨cache,b⟩,before,after⟩
    exact ⟨⟨cache,b⟩,before,step_iff.mp after⟩
  · rintro ⟨u,before,after⟩; exact ⟨(),world u,before,step_iff.mpr after⟩

theorem append : Executes path body timing base (n+m) s t ↔
    ∃ u, Executes path body timing base n s u ∧ Executes path body timing (base+n) m u t := by
  induction m generalizing t with
  | zero =>
    exact ⟨fun h => ⟨t,h,nil_iff.mpr rfl⟩,
      fun ⟨_,before,after⟩ => (nil_iff.mp after) ▸ before⟩
  | succ m ih =>
    rw [Nat.add_succ,last_iff,← Nat.add_assoc]
    constructor
    · rintro ⟨v,ran,last⟩
      obtain ⟨u,l,r⟩ := ih.mp ran
      exact ⟨u,l,last_iff.mpr ⟨v,r,last⟩⟩
    · rintro ⟨u,l,r⟩
      obtain ⟨v,ran,last⟩ := last_iff.mp r
      exact ⟨v,ih.mpr ⟨u,l,ran⟩,last⟩

theorem initial_iff : Executes path body timing 0 n {} t ↔
    series path body timing n = some t := by
  induction n generalizing t with
  | zero => rw [nil_iff,series,Option.some.injEq]
  | succ n ih =>
    rw [last_iff,Nat.zero_add,series]
    constructor
    · rintro ⟨u,l,r⟩; exact Objects.Assign.bind_some_iff.mpr ⟨_,ih.mp l,r⟩
    · intro h
      obtain ⟨u,l,r⟩ := Objects.Assign.bind_some_iff.mp h
      exact ⟨u,ih.mpr l,r⟩

theorem history (h : Executes path (some (cause message)) timing 0 n {} t) :
    After path message timing n t := by
  obtain ⟨u,done,after⟩ := series_ok path message timing n
  cases Option.some.inj ((initial_iff.mp h).symm.trans done)
  exact after

theorem checkpoint (h : Executes path (some (cause message)) timing 0 (n+m) {} t) :
    ∃ u, Executes path (some (cause message)) timing 0 n {} u ∧
      u.cache = atCount (cause message) n ∧ u.calls.tasks.fresh = n ∧
      u.calls.requests = requests path n ∧
      Executes path (some (cause message)) timing n m u t := by
  obtain ⟨u,l,r⟩ := append.mp h
  have seen := history l
  rw [Nat.zero_add] at r
  exact ⟨u,l,seen.memo,seen.registry.count,seen.registry.requestsSent,r⟩

end JsProof.JSCert.Registered.FailureSeries
