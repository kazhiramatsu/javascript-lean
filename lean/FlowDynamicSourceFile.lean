import FlowDynamicSourceTrace

/-! Both registration timings must complete for the same caller and
    sources. Keep the original grammar and JavaScript fixture evidence. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceComposition
open DynamicSource (Host Loaded Phase Response Operand Script Conversion Rejects calls requests)
open ModuleDynamic (Argument Cause)
open Flow.Linear (effect fetch machine)
open Flow (Runs)

def Proven (strict : Bool) (root : Modules.File) (deps : List Modules.File)
    (s : Script) (c : Cause) : Prop :=
  DynamicSource.Reads strict root.source s ∧ ValidFiles root.name deps s.program.argument ∧
  s.program.frame.entersOnce = true ∧ s.program.test.observes c = true ∧
  ∀ early, ∃ first jobs t, Trace s c early first jobs t

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root deps s c, files = root :: deps ∧ Proven strict root deps s c

variable {strict : Bool} {files : List Modules.File} {s : Script}
  {root : Modules.File} {deps : List Modules.File} {c : Cause}

theorem proven_iff :
    Proven strict root deps s c ↔ DynamicSource.Proven strict root deps s c := by
  constructor
  · rintro ⟨read,valid,once,expected,all⟩
    obtain ⟨_,_,_,trace⟩ := all false
    obtain ⟨conversion,same⟩ := issued_iff.mp (trace_iff.mp trace).1
    refine ⟨read,once,conversion,files_iff.mp ⟨valid,same⟩,expected,fun early => ?_⟩
    obtain ⟨first,jobs,t,ran⟩ := all early
    exact ⟨t,ModuleDynamicComposition.success_iff.mp ⟨first,jobs,(trace_iff.mp ran).2⟩⟩
  · intro h
    obtain ⟨valid,same⟩ := files_iff.mpr h.rejected
    refine ⟨h.read,valid,h.entered,h.assertion,fun early => ?_⟩
    obtain ⟨t,done⟩ := h.delivered early
    obtain ⟨first,jobs,trace⟩ := ModuleDynamicComposition.success_iff.mpr done
    exact ⟨first,jobs,t,trace_iff.mpr ⟨issued_iff.mpr ⟨h.converted,same⟩,trace⟩⟩

theorem pass_iff : Pass strict files ↔ DynamicSource.Pass strict files := by
  constructor
  · rintro ⟨caller,others,code,reason,eq,h⟩
    exact ⟨caller,others,code,reason,eq,proven_iff.mp h⟩
  · rintro ⟨caller,others,code,reason,eq,h⟩
    exact ⟨caller,others,code,reason,eq,proven_iff.mpr h⟩

theorem sound (h : DynamicSource.check strict files = true) : Pass strict files :=
  pass_iff.mpr (DynamicSource.sound h)

theorem both (h : DynamicSource.check false files = true) : ∀ strict, Pass strict files :=
  fun mode => pass_iff.mpr (DynamicSource.both h mode)

theorem Proven.classified (h : Proven strict root deps s c) :
    let log := expected s.operand s.program.argument
    (∃ key msg, s.operand = .raises key msg ∧ deps = [] ∧ log = ⟨true,[key],[]⟩ ∧
      stage log = .conversion ∧ c = .conversion msg) ∨
    (∃ path f, deps = [f] ∧ DynamicSource.JavaScript root.name path f ∧
      stage log = .requested ∧ log.sent = [(.source,path)] ∧
      c = .noSource ∧ c.name = some "SyntaxError") := by
  obtain ⟨_,valid,_,_,all⟩ := h
  obtain ⟨_,_,_,trace⟩ := all true
  have issued := (trace_iff.mp trace).1
  dsimp only
  cases arg : s.program.argument with
  | object msg =>
    rw [arg] at issued valid
    obtain ⟨key,op,log,step,same⟩ := abrupt issued
    exact .inl ⟨key,msg,op,valid,log,step,same⟩
  | string path =>
    rw [arg] at issued valid
    obtain ⟨f,eq,js⟩ := valid
    exact .inr ⟨path,f,eq,js,requested issued⟩

theorem Pass.effects (h : Pass strict files) :
    ∃ caller fixtures code reason, files = caller :: fixtures ∧
      Proven strict caller fixtures code reason ∧
      ∀ early, ∃ first jobs t, Trace code reason early first jobs t ∧
        stage (expected code.operand code.program.argument) ≠ .dormant ∧
        t.engine.queue = [] ∧ t.assertions = [(reason.reason,true)] ∧
        t.reports = [ModuleDynamic.returned] ∧ t.engine.unhandled = [] := by
  obtain ⟨caller,fixtures,code,reason,eq,proven⟩ := h
  refine ⟨caller,fixtures,code,reason,eq,proven,fun early => ?_⟩
  obtain ⟨first,jobs,t,ran⟩ := proven.2.2.2.2 early
  exact ⟨first,jobs,t,ran,ran.entered,ran.effects⟩

end JsProof.Test262.DynamicSourceComposition
