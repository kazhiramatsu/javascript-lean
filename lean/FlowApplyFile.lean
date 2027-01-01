import FlowApplySeries

/-! Each accepted file has a trace from the profile's initial realm.
The counter, getter log, actual arguments, exceptions and allocated
identities remain available to any following command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyComposition
open ApplyEffects
open Objects.FunctionDispatch.Effects (Method)
open Flow.ObjectEffect (require require_iff inspect inspect_iff)
open Flow.Observation (exit record)

abbrev Source := ApplyEffects.Program

def select : Source → ApplyEffects.Body
  | .direct .. => .empty
  | .rejects .. => .bump
  | .identity .. => .identity
  | .report .. => .report
  | .rest .. => .rest

def checkAfter (p : Script Unit) (test : Store → Bool) : Script Unit :=
  p.bind fun _ => inspect test

def compile : Source → Script Unit
  | .direct es expected =>
    .read fun h =>
      let (i,s) := h.allocate (literal es)
      .write s (failure .function (.object i) expected)
  | .rejects ps count =>
    checkAfter (Flow.Series.compile trial ps) (fun s => decide (s.extra.count = count))
  | .identity self slots =>
    .read fun h =>
      let (i,s) := makeArray h slots
      .write s (expect (call .reflect self (.object i)) (.normal (.object receiver)))
  | .report slots tests =>
    .read fun h =>
      let (i,s) := makeArray h slots
      .write s (checkAfter (expect (call .reflect (.object receiver) (.object i)) (.normal .undef))
        (fun w => !tests.isEmpty && tests.all (verified w)))
  | .rest ps count =>
    checkAfter (Flow.Series.compile restored ps) (fun s => decide (s.extra.count = count))

def Accepted (strict : Bool) (p : Source) (t : Store) : Prop :=
  Flow.VM.Trace (expansion strict (select p)) (Flow.VM.start (compile p) initial)
    (Flow.VM.start (.done ()) t)

variable {strict : Bool} {p : Source} {h t : Store}

theorem after_iff {sys : Sys} {step : Script Unit} {check : Store → Bool} :
    Flow.Runs sys (checkAfter step check) h () t ↔ Flow.Runs sys step h () t ∧ check t = true := by
  rw [checkAfter,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨ok,rfl⟩ := inspect_iff.mp last
    exact ⟨first,ok⟩
  · rintro ⟨first,ok⟩
    exact ⟨(),_,first,inspect_iff.mpr ⟨ok,rfl⟩⟩

theorem runs_iff : Accepted strict p t ↔
    Flow.Runs (machine strict (select p)) (compile p) initial () t :=
  Flow.VM.execution_iff

theorem checked {assertions : List Assertion}
    (all : ∀ a ∈ assertions, observe t a.atPos = some a.expected) :
    assertions.all (verified t) = true := by
  induction assertions with
  | nil => rfl
  | cons a rest ih =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (all a (.head _)),ih (fun x mem => all x (.tail _ mem))⟩

theorem agreement : (∃ t, Accepted strict p t) ↔ Verified strict p := by
  cases p with
  | direct es e =>
    change _ ↔ Direct strict es e
    unfold Direct
    constructor
    · rintro ⟨t,all⟩
      have rejected := failure_iff.mp (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp (runs_iff.mp all)))
      exact ⟨t,rejected,rejected.preserved.2⟩
    · rintro ⟨t,proof,_⟩
      exact ⟨t,runs_iff.mpr (.read (.write (failure_iff.mpr proof)))⟩
  | rejects ps count =>
    rw [Verified]
    constructor
    · rintro ⟨t,all⟩
      have ran := runs_iff.mp all
      rw [compile,after_iff] at ran
      have steps := trials_iff.mp ran.1
      have ok := of_decide_eq_true ran.2
      exact ⟨t,steps,ok,ok.symm.trans steps.unchanged.1,steps.unchanged.2⟩
    · rintro ⟨t,steps,ok,_⟩
      exact ⟨t,runs_iff.mpr (after_iff.mpr ⟨trials_iff.mpr steps,decide_eq_true ok⟩)⟩
  | identity self slots =>
    rw [Verified,SameIdentity]
    apply exists_congr
    intro t
    rw [runs_iff,compile,Flow.Runs.read_iff]
    exact Flow.Runs.write_iff.trans normal_iff
  | report slots tests =>
    rw [Verified,Reported]
    cases prep : makeArray initial slots with
    | mk i s =>
      dsimp only
      apply exists_congr
      intro t
      rw [runs_iff,compile,Flow.Runs.read_iff,prep]
      dsimp only
      rw [Flow.Runs.write_iff,after_iff,select,normal_iff,Bool.and_eq_true]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨ne,pass⟩
        exact ⟨(fun eq => by cases eq; cases ne),fun _ mem => all_checked pass mem⟩
      · rintro ⟨ne,pass⟩
        refine ⟨?_,checked pass⟩
        cases tests with
        | nil => exact False.elim (ne rfl)
        | cons => rfl
  | rest ps count =>
    rw [Verified]
    apply exists_congr
    intro t
    rw [runs_iff,compile,after_iff,select,restorations_iff,decide_eq_true_eq]

theorem unique {u : Store} (a : Accepted strict p t) (b : Accepted strict p u) : t = u :=
  ((runs_iff.mp a).deterministic (runs_iff.mp b)).2

def Pass (dynamic strict : Bool) (src : String) :=
  ∃ ts p t, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    p.restMode = dynamic ∧ p.requiresCompile = dynamic ∧ Accepted strict p t

theorem pass_iff {dynamic strict src} :
    Pass dynamic strict src ↔ ApplyEffects.Pass dynamic strict src := by
  constructor
  · rintro ⟨ts,p,t,lex,parsed,rest,allow,ran⟩
    exact ⟨ts,p,lex,parsed,rest,allow,agreement.mp ⟨t,ran⟩⟩
  · rintro ⟨ts,p,lex,parsed,rest,allow,ok⟩
    obtain ⟨t,ran⟩ := agreement.mpr ok
    exact ⟨ts,p,t,lex,parsed,rest,allow,ran⟩

end JsProof.Test262.ApplyComposition
