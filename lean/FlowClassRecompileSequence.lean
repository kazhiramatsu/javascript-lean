import FlowClassRegExpChangeCommand

/-! Commands for the Annex B profiles share one heap and a partial map from
    identities to matchers. Separate exact checker replay from the observable
    behavior specified by each profile's judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Flow (Runs)
open Flow.Linear (machine expansion)
open Flow.Recompile (Same)
variable {C A : Type} {m n t : Machine}

structure Schedule (C : Type) where
  command : Policy → C → Plan Unit
  step : Machine → C → Option Machine
  Step : Machine → C → Machine → Prop
  execute : Machine → List C → Option Machine
  Ran : Machine → List C → Machine → Prop
  empty : ∀ m, execute m [] = some m
  cons : ∀ m c cs, execute m (c :: cs) = (step m c).bind (fun u => execute u cs)
  nil : ∀ {m t}, Ran m [] t ↔ m = t
  next : ∀ {m t c cs}, Ran m (c :: cs) t ↔ ∃ u, Step m c u ∧ Ran u cs t
  exactStep : ∀ {m t c}, Runs machine (command .checked c) m () t ↔ step m c = some t
  sound : ∀ {m t c}, Runs machine (command .observed c) m () t → Step m c t
  again : ∀ {m n t c}, Same m n → Step m c t →
    ∃ u, Runs machine (command .observed c) n () u ∧ Same t u

def Schedule.body (s : Schedule C) (policy : Policy) (cs : List C) :=
  Flow.Series.compile (s.command policy) cs

def Schedule.Trace (s : Schedule C) (policy : Policy) (m : Machine) (cs : List C) (t : Machine) :=
  Flow.VM.Trace expansion (Flow.VM.start (s.body policy cs) m) (Flow.VM.start (.done ()) t)

variable {s : Schedule C} {cs : List C}

theorem Schedule.append {policy rest} : s.Trace policy m (cs ++ rest) t ↔
    ∃ u, s.Trace policy m cs u ∧ s.Trace policy u rest t :=
  Flow.Series.trace_append

theorem Schedule.exact_iff : s.Trace .checked m cs t ↔ s.execute m cs = some t := by
  rw [Trace,Flow.VM.execution_iff,body]
  induction cs generalizing m with
  | nil => rw [Flow.Series.empty,s.empty]; exact ⟨congrArg some,Option.some.inj⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,s.cons,Objects.Assign.bind_some_iff]
    exact ⟨fun ⟨u,first,more⟩ => ⟨u,s.exactStep.mp first,ih.mp more⟩,
      fun ⟨u,first,more⟩ => ⟨u,s.exactStep.mpr first,ih.mpr more⟩⟩

theorem Schedule.witness (run : s.Trace .observed m cs t) : s.Ran m cs t := by
  rw [Trace,Flow.VM.execution_iff,body] at run
  induction cs generalizing m with
  | nil => exact s.nil.mpr (Flow.Series.empty.mp run)
  | cons c cs ih =>
    obtain ⟨u,first,more⟩ := Flow.Series.cons.mp run
    exact s.next.mpr ⟨u,s.sound first,ih more⟩

theorem Schedule.replay (eq : Same m n) (run : s.Ran m cs t) :
    ∃ u, s.Trace .observed n cs u ∧ Same t u := by
  induction cs generalizing m n with
  | nil =>
    cases s.nil.mp run
    exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Series.empty.mpr rfl),eq⟩
  | cons c cs ih =>
    obtain ⟨u,first,more⟩ := s.next.mp run
    obtain ⟨v,got,kept⟩ := s.again eq first
    obtain ⟨w,rest,last⟩ := ih kept more
    exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨_,got,Flow.VM.execution_iff.mp rest⟩),last⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
