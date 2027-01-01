import FlowDynamicOptionLoadRun
import FlowDynamicOptionDelivery
import Test262DynamicOptionLoad

/-!
Each checked index reads the same live default. The receipt must be a
single success on every permitted delivery schedule. The Script mode,
dependency format and dependency value are retained in the contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.DynamicOptionComposition.Load
open DynamicOption.Load
open Flow.Linear (Code effect fetch insist machine expansion)
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

open Modules (File)

def checkDefault (dep : File) (m : Namespace) (expected : Values.Number) :
    ModuleLiveComposition.Code Unit :=
  (ModuleLiveComposition.exported (m.db dep) dep.name "default").bind fun
    | .value (.scalar (.number n)) => insist (equal n expected) (.done ())
    | _ => .blocked "expected numeric default"

def verify (dep : File) (p : Client) (m : Namespace) : ModuleLiveComposition.Code Unit :=
  (checkDefault dep m p.expected).bind fun _ => match p.form with
    | .both _ y => checkDefault dep m y
    | _ => .done ()

structure Completed (strict : Bool) (root dep : File) (p : Client) (m : Namespace) : Prop where
  names : Modules.distinct [root.name,dep.name] = true
  source : DynamicOption.Load.Read.Parsed strict root.source p
  issued : Launched dep m.format p
  module_ : Loaded dep m
  asserted : Flow.Runs machine (verify dep p m) m.env () m.env
  done : ∀ early together, Delivered (p.evaluate m.number) early together p.form.route
    ⟨[returned],[],0⟩

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧ Completed strict root dep p m

variable {strict : Bool} {files : List File} {root dep : File} {p : Client} {m : Namespace}

theorem checkDefault_eq (h : Loaded dep m) (n : Values.Number) :
    effect (checkDefault dep m n) m.env =
      if equal m.number n then some ((),m.env) else none := by
  rw [checkDefault,Flow.Linear.sequence,Flow.Linear.runs_iff.mp h.value]
  have test (b : Bool) : effect (insist b (.done ())) m.env =
      if b then some ((),m.env) else none := by cases b <;> rfl
  exact test _

theorem verify_iff (h : Loaded dep m) :
    Flow.Runs machine (verify dep p m) m.env () m.env ↔ p.evaluate m.number = true := by
  rw [Flow.Linear.runs_iff,verify,Flow.Linear.sequence,checkDefault_eq h,
    DynamicOption.Load.Program.evaluate]
  cases first : equal m.number p.expected with
  | false => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | true =>
    cases p.form with
    | both other y =>
      change effect (checkDefault dep m y) m.env = _ ↔ (true && equal m.number y) = true
      rw [checkDefault_eq h]
      cases equal m.number y with
      | false => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
      | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem completed_iff : Completed strict root dep p m ↔
    DynamicOption.Load.Completed strict root dep p m := by
  constructor
  · intro h
    exact ⟨h.names,h.source,launched_iff.mp h.issued,loaded_iff.mp h.module_,
      verified ((verify_iff h.module_).mp h.asserted),fun e t => delivery_iff.mp (h.done e t)⟩
  · intro h
    have loaded := loaded_iff.mpr h.module_
    exact ⟨h.names,h.source,launched_iff.mpr h.issued,loaded,
      (verify_iff loaded).mpr ((once p m.number false false).mp (h.done false false)),
      fun e t => delivery_iff.mpr (h.done e t)⟩

theorem pass_iff : Pass strict files ↔ DynamicOption.Load.Pass strict files :=
  ⟨fun ⟨_,_,_,_,same,h⟩ => ⟨_,_,_,_,same,completed_iff.mp h⟩,
   fun ⟨_,_,_,_,same,h⟩ => ⟨_,_,_,_,same,completed_iff.mpr h⟩⟩

theorem sound (ok : DynamicOption.Load.check strict files = true) : Pass strict files :=
  pass_iff.mpr (DynamicOption.Load.sound ok)

theorem both (ok : DynamicOption.Load.check true files = true) : ∀ strict, Pass strict files :=
  fun strict => pass_iff.mpr (DynamicOption.Load.both ok strict)

theorem Completed.quiet {early together : Bool} {out : Observation}
    (ok : Completed strict root dep p m)
    (run : Delivered (p.evaluate m.number) early together p.form.route out) :
    out = ⟨[returned],[],0⟩ := run.all_orders (ok.done false false)

end JsProof.Test262.DynamicOptionComposition.Load
