import FlowClassRecompileSequence

/-! Initialize the binding or receiver once, then thread its exact machine
    through the list of commands. Preserve every slot across observational replay. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Flow (Runs)
open Flow.Linear (machine expansion)
open Flow.Recompile (Same)
variable {C A : Type} {m n t : Machine}

structure Session (A C : Type) where
  init : Machine
  entry : Plan A
  entered : A → Machine → Prop
  steps : A → Schedule C
  script : List C
  valid : ∀ {a m}, Runs machine entry init a m → entered a m
  make : ∀ {a m}, entered a m → ∃ n, Runs machine entry init a n ∧ Same m n

def Session.program (s : Session A C) (policy : Policy) :=
  s.entry.bind fun a => (s.steps a).body policy s.script

def Session.Trace (s : Session A C) (policy : Policy) (t : Machine) :=
  Flow.VM.Trace expansion
    (Flow.VM.start (s.program policy) s.init) (Flow.VM.start (.done ()) t)

variable {s : Session A C}

theorem Session.split {policy} :
    s.Trace policy t ↔ ∃ a m, Runs machine s.entry s.init a m ∧
      (s.steps a).Trace policy m s.script t := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  exact ⟨fun ⟨_,_,ready,ran⟩ => ⟨_,_,ready,Flow.VM.execution_iff.mpr ran⟩,
    fun ⟨_,_,ready,ran⟩ => ⟨_,_,ready,Flow.VM.execution_iff.mp ran⟩⟩

theorem Session.exact_iff :
    s.Trace .checked t ↔ ∃ a m, Runs machine s.entry s.init a m ∧
      (s.steps a).execute m s.script = some t := by
  rw [Session.split]
  exact ⟨fun ⟨a,m,ready,ran⟩ => ⟨a,m,ready,Schedule.exact_iff.mp ran⟩,
    fun ⟨a,m,ready,ran⟩ => ⟨a,m,ready,Schedule.exact_iff.mpr ran⟩⟩

theorem Session.witness (trace : s.Trace .observed t) :
    ∃ a m, s.entered a m ∧ (s.steps a).Ran m s.script t := by
  obtain ⟨a,m,ready,ran⟩ := Session.split.mp trace
  exact ⟨a,m,s.valid ready,Schedule.witness ran⟩

theorem Session.replay {a} (ready : s.entered a m) (ran : (s.steps a).Ran m s.script t) :
    ∃ u, s.Trace .observed u ∧ Same t u := by
  obtain ⟨n,first,kept⟩ := s.make ready
  obtain ⟨u,last,eq⟩ := Schedule.replay kept ran
  exact ⟨u,Session.split.mpr ⟨a,n,first,last⟩,eq⟩

theorem Session.complete_iff : (∃ t, s.Trace .observed t) ↔
    ∃ a m t, s.entered a m ∧ (s.steps a).Ran m s.script t := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,first,last⟩ := Session.witness ran
    exact ⟨_,_,_,first,last⟩
  rintro ⟨_,_,_,first,last⟩
  obtain ⟨_,ran,_⟩ := Session.replay first last
  exact ⟨_,ran⟩

theorem Session.checked_iff {dispatch : Option Machine}
    (exact_run : ∀ {t}, s.Trace .checked t ↔ dispatch = some t) :
    (∃ t, s.Trace .checked t) ↔ dispatch.isSome = true := by
  constructor
  · rintro ⟨_,hit⟩
    rw [exact_run.mp hit]
    rfl
  intro ok
  cases hit : dispatch with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,exact_run.mpr hit⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
