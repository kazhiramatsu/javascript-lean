import FlowClassStaticGroup

/-! File equivalence preserves the registration's array-comparison
    requirement, strictness, checked syntax and exact final world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassStatic.StaticFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq Cell)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.Properties (Fields)
open Flow.Linear.Commands (receipt)
open SuperMethod.MethodFlow renaming Code → Instruction

def realm : Program → World
  | .locked x _ => initial x
  | .series .. => SuperErrors.initial

def compile : Program → Instruction Unit
  | .locked _ checks => locked checks
  | .series _ checks => groups checks

theorem compiled (strict p) :
    effect (compile p) (realm p) = (p.run strict).map receipt := by
  cases p with
  | locked x checks => exact locked_effect checks (initial x)
  | series _ checks => exact groups_effect checks _

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (realm p))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t :=
  (Flow.Linear.Commands.trace (compiled strict p)).trans run_iff

def Pass (arrays strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.ordered = arrays ∧ Executed p t

theorem pass_iff {arrays strict effective} :
    Pass arrays strict effective ↔ ClassStatic.Pass arrays strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mpr h⟩

end JsProof.Test262.ClassStatic.StaticFlow
