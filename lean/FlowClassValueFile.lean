import FlowClassValueObserve

/-! The source-level relation and the VM trace have the same final
    heap. The intermediate class state exposes the recorded methods,
    instance identity, private slots and closure captures. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)

def compile (p : Program) : Flow.Linear.Code World Unit :=
  (prepare p).bind fun s =>
  (isolate s (Flow.Series.compile command p.checks)).bind fun r =>
  .write r.2.heap (.done ())

theorem compiled (strict p) :
    effect (compile p) ObjectBox.initial = (p.run strict).map receipt := by
  rw [compile,sequence,prepared,Program.run]
  cases p.prepare with
  | none => rfl
  | some s =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,commands]
    cases runAll s p.checks <;> rfl

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) ObjectBox.initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassFieldValue.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

theorem phases {p h} :
    Executed p h ↔
      ∃ s t, Flow.VM.Trace Flow.Linear.expansion
          (Flow.VM.start (prepare p) ObjectBox.initial) (Flow.VM.start (.done s) s.heap) ∧
        Flow.VM.Trace Flow.Linear.expansion
          (Flow.VM.start (Flow.Series.compile command p.checks) s) (Flow.VM.start (.done ()) t) ∧
        t.heap = h := by
  rw [executed_iff (strict := false)]
  constructor
  · rintro ⟨s,t,made,ran,last⟩
    exact ⟨s,t,prepared_iff.mpr ⟨made,rfl⟩,commands_iff.mpr ran,last⟩
  · rintro ⟨s,t,made,ran,last⟩
    exact ⟨s,t,(prepared_iff.mp made).1,commands_iff.mp ran,last⟩

end JsProof.Test262.ClassFieldValue.ValueFlow
