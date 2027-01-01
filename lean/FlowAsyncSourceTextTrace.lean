import FlowAsyncSourceTextObserve

/-! Successful execution installs and observes identical ordered
    sequences. The slot log uses the generated or captured text. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSourceTextComposition
open AsyncSourceText (Definition Binding Assertion Policy Address)
open Values (Text)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open AsyncSourceText (Observed policy)

def program (required : Policy) (p : AsyncSourceText.Program) : Code Unit :=
  insist (decide (policy p = required)) <| insist (!p.definitions.isEmpty) <|
    (allocate p.definitions).bind fun slots => observe slots p.checks

def Trace (required : Policy) (p : AsyncSourceText.Program) (s t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program required p) s) (Flow.VM.start (.done ()) t)

def Success (required : Policy) (p : AsyncSourceText.Program) : Prop :=
  ∃ t, Trace required p {} t

variable {bs : List Binding} {checks : List Assertion} {required : Policy}
  {p : AsyncSourceText.Program} {s t : World}

theorem observed_iff :
    Observed bs checks ↔ ready bs = true ∧ bs.map actual = checks.map claim := by
  constructor
  · intro ok
    induction ok with
    | done => exact ⟨rfl,rfl⟩
    | @next _ _ b a hn hs _ ih =>
      obtain ⟨available,eq⟩ := AsyncSourceText.stringify_iff.mp hs
      have head : actual b = claim a := Prod.ext hn eq
      refine ⟨Bool.and_eq_true_iff.mpr ⟨available,ih.1⟩,?_⟩
      rw [List.map_cons,List.map_cons,head,ih.2]
  · intro ok
    induction bs generalizing checks with
    | nil => cases checks with
      | nil => exact .done
      | cons => cases ok.2
    | cons b bs ih =>
      cases checks with
      | nil => cases ok.2
      | cons a rest =>
        obtain ⟨valid,same⟩ := ok
        rw [ready,List.all_cons,Bool.and_eq_true] at valid
        rw [List.map_cons,List.map_cons] at same
        obtain ⟨head,tail⟩ := List.cons.inj same
        exact .next (congrArg Prod.fst head)
          (AsyncSourceText.stringify_iff.mpr ⟨valid.1,congrArg Prod.snd head⟩)
          (ih ⟨valid.2,tail⟩)

def finished (s : World) (p : AsyncSourceText.Program) : World :=
  ⟨s.functions ++ p.definitions.map actual,s.observations ++ p.definitions.map actual⟩

theorem trace_iff : Trace required p s t ↔
    policy p = required ∧ AsyncSourceText.Success p ∧ t = finished s p := by
  rw [Trace,Flow.VM.execution_iff,program,guard_iff,guard_iff,decide_eq_true_eq,
    Bool.not_eq_true',Runs.bind_iff,AsyncSourceText.Success,observed_iff]
  constructor
  · rintro ⟨authority,nonempty,cs,mid,start,done⟩
    obtain ⟨available,rfl,rfl⟩ := allocation.mp start
    obtain ⟨eq,rfl⟩ := observation.mp done
    exact ⟨authority,⟨nonempty,available,eq⟩,rfl⟩
  · rintro ⟨authority,⟨nonempty,available,same⟩,rfl⟩
    exact ⟨authority,nonempty,_,_,allocation.mpr ⟨available,rfl,rfl⟩,
      observation.mpr ⟨same,rfl⟩⟩

theorem success_iff : Success required p ↔ policy p = required ∧ AsyncSourceText.Success p := by
  constructor
  · rintro ⟨last,h⟩
    obtain ⟨auth,ok,_⟩ := trace_iff.mp h
    exact ⟨auth,ok⟩
  · rintro ⟨auth,ok⟩
    exact ⟨_,trace_iff.mpr ⟨auth,ok,rfl⟩⟩

theorem checked : AsyncSourceText.checkFor required p = true ↔ Success required p := by
  rw [AsyncSourceText.checkFor,Bool.and_eq_true,decide_eq_true_eq,
    AsyncSourceText.check_iff,success_iff]

theorem Trace.logs (h : Trace required p {} t) :
    t.functions = p.definitions.map actual ∧ t.observations = p.checks.map claim ∧
    t.functions = t.observations := by
  obtain ⟨_,⟨_,ok⟩,rfl⟩ := trace_iff.mp h
  exact ⟨rfl,(observed_iff.mp ok).2,rfl⟩

theorem Trace.no_dynamic (h : Trace .source p s t) {b : Binding} (mem : b ∈ p.definitions) :
    b.value.dynamicCode = false := AsyncSourceText.source_policy (trace_iff.mp h).1 mem

end JsProof.Test262.AsyncSourceTextComposition
