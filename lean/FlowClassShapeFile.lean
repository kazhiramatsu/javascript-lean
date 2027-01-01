import FlowClassShapeObserve

/-! The complete trace shares the definition's layout, captures and
    heap with all following observations. A prefix/suffix boundary
    can be placed after any number of source queries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassShape.ShapeFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow renaming Code → Instruction
open SuperMethod.MethodFlow (Answer Dispatcher)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Classes.Restricted (RestrictedKey)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)

def compile (p : Program) : Instruction Unit :=
  (setup p).bind fun s => Flow.Series.compile (query s) p.checks

theorem compiled (strict p) :
    effect (compile p) p.initial = (p.run strict).map receipt := by
  rw [compile,sequence,setup_effect,Program.run]
  cases p.setup with
  | none => rfl
  | some pair => exact observations ..

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) p.initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassShape.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

theorem split_queries {p : Program} {h xs ys} (parts : p.checks = xs ++ ys) :
    Executed p h ↔ ∃ s t u, Ready p s t ∧ ClassShape.Executed s t xs u ∧
      ClassShape.Executed s u ys h := by
  rw [Executed,Flow.VM.execution_iff,compile,Flow.Runs.bind_iff,parts]
  constructor
  · rintro ⟨s,t,installed,checked⟩
    obtain ⟨u,left,right⟩ := Flow.Series.append.mp checked
    exact ⟨s,t,u,ready.mp (Flow.VM.execution_iff.mpr installed),
      ClassShape.executed_iff.mp ((Flow.Linear.Commands.exact_run (observations ..)).mp left),
      ClassShape.executed_iff.mp ((Flow.Linear.Commands.exact_run (observations ..)).mp right)⟩
  · rintro ⟨s,t,u,installed,left,right⟩
    exact ⟨s,t,Flow.VM.execution_iff.mp (ready.mpr installed),Flow.Series.append.mpr
      ⟨u,(Flow.Linear.Commands.exact_run (observations ..)).mpr (ClassShape.executed_iff.mpr left),
        (Flow.Linear.Commands.exact_run (observations ..)).mpr (ClassShape.executed_iff.mpr right)⟩⟩

end JsProof.Test262.ClassShape.ShapeFlow
