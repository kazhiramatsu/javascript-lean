import FlowDescriptorsStatement

/-!
VM characterization of the two descriptor profiles. The setup handles
all declarations once in a fresh store. A split execution reuses the
entire middle heap including bindings, allocations and callback records.
A successful trace still requires the original observation obligation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {program xs ys : List Statement} {m : Modes}

def compile (strict helper : Bool) : List Statement → Code Unit :=
  Flow.Series.compile (checked strict helper)

def Executes (strict helper : Bool) (h : Store) (program : List Statement) (t : Store) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile strict helper program) h)
    (Flow.VM.start (.done ()) t)

theorem sequence_iff :
    Runs sys (compile strict helper program) h () t ↔ Sequence strict helper h program t := by
  induction program generalizing h with
  | nil =>
    rw [compile,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s more ih =>
    rw [compile,Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      exact .next (checked_iff.mp head) (ih.mp tail)
    · intro steps
      cases steps with
      | next first rest => exact ⟨_,checked_iff.mpr first,ih.mpr rest⟩

theorem execution_iff : Executes strict helper h program t ↔ Sequence strict helper h program t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem run_iff : Executes strict helper h program t ↔ run strict helper h program = some t :=
  execution_iff.trans DescriptorScripts.run_iff.symm

theorem append_iff : Executes strict helper h (xs ++ ys) t ↔
    ∃ mid, Executes strict helper h xs mid ∧ Executes strict helper mid ys t :=
  Flow.Series.trace_append

theorem unique (a : Executes strict helper h program t) (b : Executes strict helper h program u) :
    t = u :=
  (execution_iff.mp a).deterministic (execution_iff.mp b)

theorem valid (a : Executes strict helper h program t) (clean : h.extra.invalid = false) :
    t.extra.invalid = false :=
  (execution_iff.mp a).valid clean

theorem prefix_failure (bad : run strict helper h xs = none) :
    ¬ Executes strict helper h (xs ++ ys) t := by
  intro full
  obtain ⟨_,head,_⟩ := append_iff.mp full
  have ok := run_iff.mp head
  rw [bad] at ok
  cases ok

def scriptPlan (strict helper : Bool) (p : List Statement) : Code Unit :=
  follow (setup p) (compile strict helper p)

def File (strict helper : Bool) (p : List Statement) (t : Store) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan strict helper p) fresh)
    (Flow.VM.start (.done ()) t)

theorem file_iff :
    File strict helper program t ↔ Executes strict helper (initial program) program t := by
  rw [File,Flow.VM.execution_iff,scriptPlan,follow_iff,Executes,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,start,ran⟩
    cases setup_iff.mp start
    exact ran
  · intro ran
    exact ⟨_,setup_iff.mpr rfl,ran⟩

theorem split_iff : File strict helper (xs ++ ys) t ↔
    ∃ mid, Executes strict helper (initial (xs ++ ys)) xs mid ∧
      Executes strict helper mid ys t :=
  file_iff.trans append_iff

theorem final_iff : File strict helper program t ↔
    run strict helper (initial program) program = some t :=
  file_iff.trans run_iff

def Completes (strict helper : Bool) (program : List Statement) : Prop :=
  obligation program = true ∧ ∃ t, File strict helper program t

theorem completes_iff :
    Completes strict helper program ↔ DescriptorScripts.Completes strict helper program :=
  and_congr_right fun _ => exists_congr fun _ => file_iff.trans execution_iff

theorem check_iff : check m helper program = true ↔
    ∀ strict, m.includes strict = true → Completes strict helper program := by
  rw [DescriptorScripts.check_iff]
  exact ⟨fun ok b included => completes_iff.mpr (ok b included),
    fun ok b included => completes_iff.mp (ok b included)⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parse ts = some p ∧ Completes strict helper p

theorem pass_iff {effective : String} :
    Pass helper strict effective ↔ DescriptorScripts.Pass helper strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => completes_iff

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Statement}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
    check_iff.mp evaluated strict required⟩

end JsProof.Test262.Descriptors
