import FlowClassShapeInstall

/-! Preserve the outer binding and heritage selection effects. The
    derived class sees the newly bound parent, and its own binding
    becomes visible only after the last successful member definition. -/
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
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)
open ClassStatic.StaticFlow (blank blank_effect)
open ClassBuild.BuildFlow (build build_effect extendsClass extends_effect)

def heritage : Bool → Instruction Parent
  | false => .done ClassStatic.ordinaryParent
  | true =>
    (blank "A").bind fun cls =>
    .read fun t => .write (put t "A" (.object cls.ctor)) (extendsClass cls.ctor)

theorem heritage_effect (derived h) : effect (heritage derived) h = parent h derived := by
  cases derived with
  | false => rfl
  | true =>
    rw [heritage,sequence,blank_effect,parent,ite_eq_left (Eq.refl true)]
    cases ClassStatic.blank h "A" with
    | none => rfl
    | some pair => exact extends_effect ..

def setup (p : Program) : Instruction Scope :=
  (heritage p.cls.derived).bind fun base =>
  (build p.cls.display base).bind fun cls =>
  .read fun u =>
  (isolate ⟨u,[]⟩ (Flow.Series.compile (place cls) p.cls.members)).bind fun pair =>
  .write (put pair.2.heap p.cls.name (.object cls.ctor))
    (.done ⟨p.cls,cls,pair.2.functions⟩)

theorem setup_effect (p) : effect (setup p) p.initial = p.setup := by
  rw [setup,sequence,heritage_effect,Program.setup]
  cases parent p.initial p.cls.derived with
  | none => rfl
  | some pair =>
    rcases pair with ⟨base,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,build_effect]
    cases ClassBuild.build t p.cls.display base with
    | none => rfl
    | some pair =>
      rcases pair with ⟨cls,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,isolate_eq,installation]
      cases install cls ⟨u,[]⟩ p.cls.members <;> rfl

theorem ready {p s t} : Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (setup p) p.initial) (Flow.VM.start (.done s) t) ↔ Ready p s t := by
  rw [Flow.Linear.trace_iff,setup_effect,ready_iff]

end JsProof.Test262.ClassShape.ShapeFlow
