import JModelModuleGoalRead
import JModelModuleUnit
import FlowModuleLiveFile
import Test262DynamicCoerce

/-!
Read namespace exports in the live environment of their originating
module. Keep the precise callable and constant result cell used for
valueOf and toString, including the missing key in each namespace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoerceRead
open Test262 Test262.DynamicCoerce
open DynamicArgument (Namespace)
open Modules (File)
open Flow (System Runs)
open Flow.Linear (machine)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {m : Namespace} {key : String} {r : ModuleLive.Completion}
  {file : File} {root : String} {v : View} {p : DynamicCoerce.Program}

def Member (m : Namespace) (key : String) (r : ModuleLive.Completion) :=
  Runs machine (ModuleLiveComposition.member m.db key (.space m.src.name)) m.slots r m.slots

theorem member_iff : Member m key r ↔ m.read key = some r := by
  rw [Member,Flow.Linear.runs_iff,ModuleLiveComposition.member_eq,Namespace.read]
  cases ModuleLive.member m.db m.slots key (.space m.src.name) with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

def Exports (sys : System W Q R) (s : W) (root : String) (file : File) (v : View) :=
  (DynamicArgument.host root file).valid file.name = true ∧
    Runs sys (ModuleUnit.source file) s v.live.src s ∧
    v.live.src.name = file.name ∧ v.live.src.code.all passive = true ∧
    ModuleLiveComposition.Evaluated [v.live.src] file.name v.live.slots ∧
    ModuleLive.lookup v.live.db file.name "then" = some .absent ∧
    Runs machine (ModuleLiveComposition.read ⟨file.name,ModuleLive.namespaceKey⟩)
      v.live.slots (.value (.space file.name)) v.live.slots ∧
    Member v.live "toString" (.value (value v.str)) ∧
    Member v.live "valueOf" (.value (value v.val))

theorem exports_iff : Exports sys s root file v ↔ Loaded root file v := by
  rw [Exports,ModuleUnit.source_iff,and_iff_left rfl,ModuleLiveComposition.evaluated_iff,
    ModuleLiveComposition.read_iff,and_iff_left rfl,member_iff,member_iff]
  constructor
  · rintro ⟨a,b,c,d,⟨e,f⟩,g,h,i,j⟩; exact ⟨a,b,c,d,e,f,g,h,i,j⟩
  · intro h; exact ⟨h.ready,h.source,h.name,h.closed,⟨h.linked,h.evaluated⟩,h.noThen,
      h.namespaceObject,h.strings,h.numbers⟩

theorem caller_iff {src : String} :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicCoerce.parse src) s p s ↔
      Caller strict src p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both _ strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.source

theorem invoked {hint e} (seen : Observed v hint e) (h : Exports sys s root file v) :
    ∃ slot : Slot, Member v.live (methodName hint) (.value slot.method) ∧
      Member v.live (methodName (other hint)) (.value ModuleLive.undef) ∧
      Runs machine (ModuleLiveComposition.invoke slot.site (.ordinary (.basic slot.result)) .apply)
        v.live.slots (.value (.scalar slot.result)) v.live.slots ∧
      finish hint slot.result = some e.preferred ∧
      finish (other hint) slot.result = some e.alternate := by
  obtain ⟨slot,get,missing,call,rest⟩ := seen.live (exports_iff.mp h)
  refine ⟨slot,member_iff.mpr get,member_iff.mpr missing,?_,rest⟩
  rw [Flow.Linear.runs_iff,ModuleLiveComposition.invoke_eq]
  exact call

end JsProof.JSCert.Registered.CoerceRead
