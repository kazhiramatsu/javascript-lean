import FlowClassShadowPrefix

/-! All declared identifiers are reserved before execution. Both strictness
    modes run individual descriptor plans inside the same array realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShadow.ShadowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.RequestFree (embed)
open DescriptorScripts (V Store State Scalar Action)

def command (strict : Bool) : Step → Code Unit
  | .perform c => accept strict c
  | .throws cs => invoke strict cs
  | .inspect s => embed (Descriptors.checked strict false s)

theorem advances {strict b h t} :
    Runs machine (command strict b) h () t ↔ Advances strict h b t := by
  cases b with
  | perform => exact (Flow.Linear.Commands.exact_run (accept_effect ..)).trans step_iff
  | throws cs =>
    exact (Flow.Linear.Commands.exact_run (invoke_effect ..)).trans
      (step_iff (b := .throws cs))
  | inspect s =>
    rw [command,Flow.RequestFree.runs_iff (src := Descriptors.isolated),Descriptors.checked_iff]
    constructor
    · exact .inspect
    · intro ok
      cases ok with | inspect ran => exact ran

def Path (strict : Bool) (h : Store) (p : Program) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command strict) p) h) (Flow.VM.start (.done ()) t)

theorem append {strict h p q t} :
    Path strict h (p ++ q) t ↔ ∃ mid, Path strict h p mid ∧ Path strict mid q t :=
  Flow.Series.trace_append

theorem path_iff {strict h p t} : Path strict h p t ↔ Steps strict h p t := by
  rw [Path,Flow.VM.execution_iff]
  induction p generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .done,fun ok => by cases ok; rfl⟩
  | cons b p ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,tail⟩
      exact .next (advances.mp first) (ih.mp tail)
    · intro ok
      cases ok with
      | next first tail => exact ⟨_,advances.mpr first,ih.mpr tail⟩

def declare (s : Store) : Step → Store
  | .perform c => reserve s c
  | _ => s

def program (strict : Bool) (p : Program) : Code Unit :=
  (Flow.Series.compile (prepare declare) p).bind fun _ => Flow.Series.compile (command strict) p

def Checked (strict : Bool) (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program strict p) initial) (Flow.VM.start (.done ()) t)

theorem checked_iff {strict p} : Checked strict p ↔ Verified strict p := by
  have setup (t : Store) :
      Runs machine (Flow.Series.compile (prepare declare) p) initial () t ↔
      start p = t := by
    rw [Flow.Linear.runs_iff,prepare_all]
    constructor <;> intro eq <;> cases eq <;> rfl
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨⟨⟩,mid,init,ran⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    cases (setup mid).mp init
    exact ⟨t,path_iff.mp (Flow.VM.execution_iff.mpr ran)⟩
  · rintro ⟨t,steps⟩
    exact ⟨t,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(),start p,(setup _).mpr rfl,Flow.VM.execution_iff.mp (path_iff.mpr steps)⟩)⟩

theorem both {p} : (∀ strict, Checked strict p) ↔ check p = true :=
  ⟨fun runs => checked.mpr fun mode => checked_iff.mp (runs mode),
    fun ok mode => checked_iff.mpr (checked.mp ok mode)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked strict p

theorem pass_iff {strict effective} : Pass strict effective ↔ ArrayShadow.Pass strict effective :=
  ⟨fun ⟨_,_,lexed,parsed,ok⟩ => ⟨_,_,lexed,parsed,checked_iff.mp ok⟩,
    fun ⟨_,_,lexed,parsed,ok⟩ => ⟨_,_,lexed,parsed,checked_iff.mpr ok⟩⟩

end JsProof.Test262.ArrayShadow.ShadowFlow
