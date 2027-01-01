import JModelFiles
import FlowClassPrivateOrderFile
import FlowClassOrderFile
import FlowClassReservedFile
import FlowClassPowerFile
import FlowClassAccessFile
import FlowModuleDynamicFile
import FlowDynamicSourceFile
import FlowModuleThenFile
import FlowDynamicDormantFile
import FlowDynamicDormantCompare
import FlowDynamicDormantPhase
import FlowAsyncSourceTextFile
import FlowTemporalTextFile
import FlowTemporalOptionsFile
import FlowTemporalCalendarFile
import FlowTemporalInfinityFile

/-!
The root graph, actual argument, parser result and observed completion
stay connected across the Script and Module goals. Only the selected
policy enables dynamic construction. Dormant imports execute no request.
Temporal Infinity uses an existential projection of the old final state.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem private_install :
    ClassPrivateOrder.Pass mode src ↔
      Accepted sys s ClassPrivateOrder.lexAll ClassPrivateOrder.parse mode src
        (fun p => ∃ t, ClassPrivateOrder.OrderFlow.Execution p t) := by
  rw [← ClassPrivateOrder.OrderFlow.pass_iff]
  exact execution

theorem computed_order :
    ComputedOrder.Pass mode src ↔
      Accepted sys s ComputedOrder.lex ComputedOrder.parse mode src
        (fun p => ∃ log h, ComputedOrder.OrderFlow.Execution p log h) := by
  rw [accepted_iff, ← ComputedOrder.OrderFlow.pass_iff]
  rfl

theorem computed_reserved :
    ComputedReserved.Pass mode src ↔
      Accepted sys s ComputedReserved.lex ComputedReserved.parse mode src
        (fun p => ∃ answer t, ComputedReserved.ReservedFlow.Execution mode p answer t) := by
  rw [accepted_iff, ← ComputedReserved.ReservedFlow.pass_iff]
  rfl

theorem computed_power :
    ComputedPower.Pass mode src ↔
      Accepted sys s ComputedPower.lex ComputedPower.parse mode src
        ComputedPower.PowerFlow.Valid := by
  rw [accepted_iff, ← ComputedPower.PowerFlow.pass_iff]
  rfl

theorem computed_access :
    ComputedAccess.Pass mode src ↔
      Accepted sys s ComputedAccess.lex ComputedAccess.parse mode src
        (fun p => ∃ t, ComputedAccess.AccessFlow.Execution p t) := by
  rw [accepted_iff, ← ComputedAccess.AccessFlow.pass_iff]
  rfl

theorem async_text {policy} :
    AsyncSourceText.Pass policy mode src ↔
      Accepted sys s AsyncSourceText.lexAll AsyncSourceText.parse mode src
        (AsyncSourceTextComposition.Success policy) := by
  rw [accepted_iff, ← AsyncSourceTextComposition.pass_iff]
  rfl

theorem temporal_text {helpers} :
    TemporalText.Pass helpers mode src ↔
      Accepted sys s TemporalText.lexAll TemporalText.parse mode src
        (TemporalTextComposition.File helpers mode) := by
  rw [accepted_iff, ← TemporalTextComposition.pass_iff]
  rfl

theorem temporal_options :
    TemporalOptions.Pass mode src ↔
      Accepted sys s TemporalOptions.lexAll TemporalOptions.parse mode src
        (TemporalOptionsComposition.File mode) := by
  rw [accepted_iff, ← TemporalOptionsComposition.pass_iff]
  rfl

theorem temporal_calendar :
    TemporalCalendar.Pass mode src ↔
      Accepted sys s TemporalCalendar.lexAll TemporalCalendar.parse mode src
        (TemporalCalendarComposition.File mode) := by
  rw [accepted_iff, ← TemporalCalendarComposition.pass_iff]
  rfl

theorem temporal_infinity :
    TemporalInfinity.Pass mode src ↔
      Accepted sys s TemporalInfinity.lexAll TemporalInfinity.parse mode src
        (TemporalInfinityComposition.File mode) := by
  rw [accepted_iff, ← TemporalInfinityComposition.pass_iff]
  rfl

open Flow (Plan Runs)
variable {files : List Modules.File}

def resolveInput {A : Type} : Option A → Plan W Q R A
  | none => .blocked "unsupported dynamic import grammar"
  | some program => .done program

theorem resolve_iff {A : Type} {a : A} {input : Option A} :
    Runs sys (resolveInput input) s a s ↔ input = some a := by
  cases input with
  | none => constructor <;> intro bad <;> cases bad
  | some value =>
    rw [resolveInput,Runs.done_iff,Option.some.injEq]
    exact ⟨And.left,fun eq => ⟨eq,rfl⟩⟩

def entryFile : List Modules.File → Plan W Q R (Modules.File × List Modules.File)
  | [] => .blocked "a dynamic import requires an entry"
  | root::rest => .done (root,rest)

theorem entry_iff {root : Modules.File} {deps : List Modules.File} :
    Runs sys (entryFile files) s (root,deps) s ↔ files = root::deps := by
  cases files with
  | nil => constructor <;> intro bad <;> cases bad
  | cons file rest => rw [entryFile,Runs.done_iff,Prod.mk.injEq,List.cons.injEq]
                      exact ⟨And.left,fun eq => ⟨eq,rfl⟩⟩

theorem dynamic_failure {goal absent} :
    ModuleDynamic.Pass goal absent files ↔
      ∃ root deps ts p c,
        Runs sys (entryFile files) s (root,deps) s ∧
        Runtime.Lex.Scanned goal.annexB true (bytes root.source) ts ∧
        Runs sys (resolveInput (ModuleDynamic.Read.parse ts)) s p s ∧
        p.frame.entersOnce = true ∧
        ModuleDynamicComposition.Failure ⟨root.name,absent,deps⟩ p.argument c ∧
        p.test.observes c = true ∧ ∀ early, ∃ last, ModuleDynamicComposition.Success p c early last := by
  rw [← ModuleDynamicComposition.pass_iff]
  constructor
  · rintro ⟨root,deps,p,c,eq,⟨ts,scan,read⟩,enter,fail,test,run⟩
    exact ⟨root,deps,ts,p,c,entry_iff.mpr eq,scan,resolve_iff.mpr read,enter,fail,test,run⟩
  · rintro ⟨root,deps,ts,p,c,entry,scan,read,enter,fail,test,run⟩
    exact ⟨root,deps,p,c,entry_iff.mp entry,⟨ts,scan,resolve_iff.mp read⟩,enter,fail,test,run⟩

theorem module_then {ctx} :
    ModuleThen.Pass ctx files ↔
      ∃ root rest ts r t, Runs sys (entryFile files) s (root,rest) s ∧
        Modules.fileFormat root.name = some .javascript ∧
        Runtime.Lex.Scanned ctx.goal.annexB true (bytes root.source) ts ∧
        Runs sys (resolveInput (ModuleThen.Read.resolve (ModuleThen.Read.grammar ctx) root ts rest)) s r s ∧
        ModuleThenComposition.Success r t := by
  rw [← ModuleThenComposition.pass_iff]
  constructor
  · rintro ⟨r,t,⟨root,rest,ts,eq,format,scan,read⟩,steps⟩
    exact ⟨root,rest,ts,r,t,entry_iff.mpr eq,format,scan,resolve_iff.mpr read,steps⟩
  · rintro ⟨root,rest,ts,r,t,entry,format,scan,read,steps⟩
    exact ⟨r,t,⟨root,rest,ts,entry_iff.mp entry,format,scan,resolve_iff.mp read⟩,steps⟩

theorem dynamic_source :
    DynamicSource.Pass mode files ↔
      ∃ root deps ts p c, Runs sys (entryFile files) s (root,deps) s ∧
        Negative.Imports.Permitted mode (DynamicDormant.phaseSite "source") ∧
        Runtime.Lex.Scanned true true (bytes root.source) ts ∧
        Runs sys (resolveInput (DynamicSource.parse ts)) s p s ∧
        DynamicSourceComposition.ValidFiles root.name deps p.program.argument ∧
        p.program.frame.entersOnce = true ∧ p.program.test.observes c = true ∧
        ∀ early, ∃ first jobs t, DynamicSourceComposition.Trace p c early first jobs t := by
  rw [← DynamicSourceComposition.pass_iff]
  constructor
  · rintro ⟨root,deps,p,c,eq,⟨allowed,ts,scan,read⟩,terms⟩
    exact ⟨root,deps,ts,p,c,entry_iff.mpr eq,allowed,scan,resolve_iff.mpr read,terms⟩
  · rintro ⟨root,deps,ts,p,c,entry,allowed,scan,read,terms⟩
    exact ⟨root,deps,p,c,entry_iff.mp entry,⟨allowed,ts,scan,resolve_iff.mp read⟩,terms⟩

theorem dormant {closure} :
    DynamicDormant.Observes mode src closure ↔
      ∃ ts p, Runs sys (resolveInput (DynamicSyntax.tokens mode src)) s ts s ∧
        Runs sys (resolveInput (DynamicDormant.parse ts)) s p s ∧
        DynamicDormantComposition.Normal mode p ∧
        (p.final mode).completion = DynamicDormant.expect closure mode p.id := by
  rw [← DynamicDormantComposition.observes_iff]
  constructor
  · rintro ⟨p,⟨ts,scan,read⟩,steps⟩
    exact ⟨ts,p,resolve_iff.mpr scan,resolve_iff.mpr read,steps⟩
  · rintro ⟨ts,p,scan,read,steps⟩
    exact ⟨p,⟨ts,resolve_iff.mp scan,resolve_iff.mp read⟩,steps⟩

theorem dormant_phase {phase closure} :
    DynamicDormant.Phased.Observes phase mode src closure ↔
      ∃ ts p, Runtime.Lex.Scanned true true (bytes src) ts ∧
        Runs sys (resolveInput (DynamicDormant.parseWith phase ts)) s p s ∧
        DynamicDormantComposition.Normal mode p ∧
        (p.final mode).completion = DynamicDormant.expect closure mode p.id := by
  rw [← DynamicDormantComposition.Phased.observes_iff]
  constructor
  · rintro ⟨ts,p,scan,read,steps⟩
    exact ⟨ts,p,scan,resolve_iff.mpr read,steps⟩
  · rintro ⟨ts,p,scan,read,steps⟩
    exact ⟨ts,p,scan,resolve_iff.mp read,steps⟩

end JsProof.JSCert.Registered.Files
