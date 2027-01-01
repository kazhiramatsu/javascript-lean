import FlowClassStaticDefine

/-! Successful installation feeds the next element its exact world.
    The protected prototype check instead requires the actual failed
    definition and retains the world just after body preparation. -/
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

def installOne (id : ObjectId) (el : Element) : Script Unit :=
  (define id el).bind fun
    | .normal (.object result) => insist (decide (result = id)) (.done ())
    | _ => .blocked "static installation failed"

def install (id : ObjectId) := Flow.Series.compile (installOne id)

theorem install_effect (id es s) :
    effect (install id es) s = (ClassStatic.install id s es).map receipt := by
  unfold install
  induction es generalizing s with
  | nil => rfl
  | cons el es ih =>
    rw [Flow.Series.compile,sequence,installOne,sequence,define_effect,ClassStatic.install]
    cases ClassStatic.define s id el with
    | none => rfl
    | some pair =>
      rcases pair with ⟨status,t⟩
      cases status with
      | normal v =>
        cases v with
        | object result =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (result = id)
          · rfl
          exact ih t
        | _ => rfl
      | _ => rfl

theorem install_iff {id es s t} :
    Flow.Runs machine (install id es) s () t ↔ Installed id s es t :=
  (Flow.Linear.Commands.exact_run (install_effect id es s)).trans ClassStatic.install_iff

def attempt (a : Attempt) : Instruction Unit :=
  (blank a.className).bind fun cls =>
  .read fun t =>
  insist (decide (a.element.name.resolve t = some (key "prototype"))) <|
  (isolate {heap := t} (define cls.ctor a.element)).bind fun
    | (.typeError,after) => .write after.heap (.done ())
    | _ => .blocked "expected rejected class prototype definition"

theorem attempt_effect (a h) :
    effect (attempt a) h = (a.run h).map receipt := by
  rw [attempt,sequence,blank_effect,Attempt.run]
  cases ClassStatic.blank h a.className with
  | none => rfl
  | some pair =>
    rcases pair with ⟨cls,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases decide (a.element.name.resolve t = some (key "prototype"))
    · rfl
    dsimp only [guard,insist,Option.pure_def]
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,define_effect]
    cases ClassStatic.define {heap := t} cls.ctor a.element with
    | none => rfl
    | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

theorem attempt_iff {a h w} :
    Flow.Runs machine (attempt a) h () w ↔ a.Caught h w :=
  (Flow.Linear.Commands.exact_run (attempt_effect a h)).trans ClassStatic.attempt_iff

def locked := Flow.Series.compile attempt

theorem locked_effect (checks h) :
    effect (locked checks) h = (ClassStatic.locked h checks).map receipt :=
  Flow.Linear.Commands.series (run := fun s a => a.run s)
    (walk := ClassStatic.locked) attempt_effect (fun _ => rfl) (fun _ _ _ => rfl) h checks

end JsProof.Test262.ClassStatic.StaticFlow
