import FlowClassSlotSetup
import FlowClassEventsMap

/-! Evaluate the primitive arguments first. The same heap receives
    the fresh object, callee fields and initial parameter bindings. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def literal (x : Scalar) : Code V :=
  fetch x.eval fun v => .done (.primitive v)

theorem literal_effect (h x) : Flow.Linear.Query.Reads h (literal x) (scalarValue x) := by
  rw [literal,scalarValue]; cases x.eval <;> rfl

def inputs := Flow.Events.compile literal

theorem inputs_effect (h xs) :
    Flow.Linear.Query.Reads h (inputs xs) (xs.mapM scalarValue) := by
  exact Flow.Linear.Query.mapped_reads (literal_effect h) xs

def launch (strict : Bool) (p : Program) : Code Focus :=
  (inputs p.args).bind fun vs =>
  (make vs).bind fun i =>
  prepare strict p vs i

theorem launch_iff {strict p m} : Move (launch strict p) fresh m ↔ Entered strict p m := by
  rw [Move,launch,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨vs,h,read,more⟩
    obtain ⟨args,rfl⟩ := (Flow.Linear.returning (inputs_effect ..)).mp read
    obtain ⟨i,h,created,start⟩ := Flow.Runs.bind_iff.mp more
    exact ⟨vs,i,h,args,made.mp created,(unpack (prepare_effect ..)).mp start⟩
  · rintro ⟨vs,i,h,args,created,start⟩
    exact ⟨_,_,(Flow.Linear.returning (inputs_effect ..)).mpr ⟨args,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨i,h,made.mpr created,(unpack (prepare_effect ..)).mpr start⟩⟩

theorem alias_count {strict p m} (ran : Move (launch strict p) fresh m) :
    m.links.length = if strict then 0 else min p.params.length p.args.length := by
  obtain ⟨vs,i,h,args,_,rfl⟩ := launch_iff.mp ran
  cases strict with
  | true => rfl
  | false =>
    change (aliases 0 p.params vs).length = min p.params.length p.args.length
    rw [alias_length,Flow.Linear.Query.map_length args]

end JsProof.Test262.ArgumentScripts.MapFlow
