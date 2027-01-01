import FlowClassKeyExpression

/-! Check the live prototype, the receiver's own descriptor and the
    recorded value only after the VM has completed the super access.
    The two strictness modes share the successful fragment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)

def check (s : Site) (a : Action) (expected v : V) : Code Unit :=
  .read fun h =>
  fetch (h.node s.home) fun obj =>
  insist (decide (obj.prototype = some s.second.id)) <|
  insist (decide (obj.own (key "p") = a.own v)) <|
  insist (decide (a.observe v h = some expected)) (.done ())

def compile (p : Program) : Code Unit :=
  (setup p).bind fun s =>
  (capture s).bind fun _ =>
  (action s p.action).bind fun v => check s p.action p.expected v

theorem compiled (strict p) :
    effect (compile p) ObjectBox.initial = (p.run strict).map receipt := by
  rw [compile,sequence,setup_effect,Program.run]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,capture_effect]
  cases p.make.capture with
  | none => rfl
  | some h =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,action_effect]
    cases p.action.execute p.make h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,w⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,check,effect]
      cases w.node p.make.home with
      | none => rfl
      | some obj =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
        cases decide (obj.prototype = some p.make.second.id) <;>
          cases decide (obj.own (key "p") = p.action.own v) <;>
          cases decide (p.action.observe v w = some p.expected) <;> rfl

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
    Pass strict effective ↔ SuperKey.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

theorem original_expression {p t} (ok : Executed p t) (strict : Bool) :
    ∃ h v, ¬ SuperRef.Parent h p.make.home p.make.first.id ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (capture p.make) p.make.heap)
        (Flow.VM.start (.done ()) h) ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (action p.make p.action) h)
        (Flow.VM.start (.done v) t) ∧
      Flow.VM.Trace Flow.Linear.expansion
        (Flow.VM.start (expression strict p.make p.action) p.make.heap)
        (Flow.VM.start (.done (.normal v)) t) := by
  obtain ⟨h,v,_,moved,changed,ran,exactExpr,_⟩ := (executed_iff (strict := strict)).mp ok
  exact ⟨h,v,changed,(Flow.Linear.Commands.trace (capture_effect p.make)).mpr
    (moved_iff.mpr moved),action_iff.mpr ran,expression_iff.mpr exactExpr⟩

end JsProof.Test262.SuperKey.KeyFlow
