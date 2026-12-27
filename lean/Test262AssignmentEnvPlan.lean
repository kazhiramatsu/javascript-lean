import Test262AssignmentEnvEffect

/-!
Certify the original reference, the intervening mutation and the
reference that a new resolution would produce. Only the original one is
used for the write. The second resolution is a separate witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open CompoundEnv (Outer property unsupported load context)

def ctx := context false unsupported

structure Plan where
  start : World
  outer : Record
  inner : Record
  before : Record
  later : Record
  step : Step
  result : V

def Program.plan (p : Program) : Plan :=
  let (outer,h) := p.outer.make p.start
  match p.effect with
  | .remove old =>
    let (id,t) := CompoundEnv.objectX h (.fresh old)
    let inner := Record.object id true
    ⟨t,outer,inner,inner,outer,.drop id old,p.result⟩
  | .create value =>
    let (id,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
    let inner := Record.object id true
    ⟨t,outer,inner,outer,inner,.insert id value,p.result⟩
  | .declare source =>
    ⟨h,outer,.frame 1,outer,.frame 1,.declare source,p.result⟩

def Plan.scope (p : Plan) := [p.inner,p.outer]

def Plan.choose (p : Plan) (h : World) (wanted : Record) : Option World := do
  let (.normal (some r),t) ← Objects.Compound.Env.resolve ctx h p.scope | none
  guard (decide (r = wanted))
  return t

def Plan.rhs (p : Plan) : Objects.Assignment.Env.Right State :=
  fun h _ => do return (.normal p.result,← p.step.run h)

def Plan.actions (p : Plan) (global : ObjectId) :=
  Objects.Assignment.Env.actions ctx global p.scope p.rhs

def Plan.execute (p : Plan) : Option World := do
  let h ← p.choose p.start p.before
  let t ← p.step.run h
  guard (decide (p.before ≠ p.later))
  let _ ← p.choose t p.later
  let (.normal (),u) ← Objects.Compound.Env.write ctx t p.before p.result | none
  return u

def Plan.Saved (p : Plan) (u : World) : Prop :=
  ∃ h t other, Resolves ctx p.start p.scope (.normal (some p.before),h) ∧
    p.step.Done h t ∧ p.before ≠ p.later ∧
    Resolves ctx t p.scope (.normal (some p.later),other) ∧
    Objects.Compound.Env.write ctx t p.before p.result = some (.normal (),u)

variable {p : Plan} {h t u : World} {r : Record}

theorem choose_iff : p.choose h r = some t ↔ Resolves ctx h p.scope (.normal (some r),t) := by
  unfold Plan.choose
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,found,ok⟩ := unpack ok
    cases status with
    | normal owner =>
      cases owner with
      | none => cases ok
      | some ref =>
        obtain ⟨_,same,done⟩ := unpack ok
        cases done
        rw [of_decide_eq_true (guarded same)] at found
        exact resolve_iff.mp found
    | _ => cases ok
  · intro ok
    exact repack (resolve_iff.mpr ok) (repack (CompoundAccess.require_eq rfl) rfl)

theorem execute_iff : p.execute = some u ↔ p.Saved u := by
  unfold Plan.execute
  constructor
  · intro ok
    obtain ⟨h,first,ok⟩ := unpack ok
    obtain ⟨t,effect,ok⟩ := unpack ok
    obtain ⟨_,distinct,ok⟩ := unpack ok
    obtain ⟨other,second,ok⟩ := unpack ok
    obtain ⟨⟨status,_⟩,put,done⟩ := unpack ok
    cases status <;> try cases done
    exact ⟨h,t,other,choose_iff.mp first,effect_iff.mp effect,
      of_decide_eq_true (guarded distinct),choose_iff.mp second,put⟩
  · rintro ⟨h,t,other,first,effect,distinct,second,put⟩
    have check : (guard (decide (p.before ≠ p.later)) : Option Unit) = some () := by
      rw [decide_eq_true distinct];rfl
    exact repack (choose_iff.mpr first) (repack (effect_iff.mpr effect)
      (repack check (repack (choose_iff.mpr second) (repack put rfl))))

theorem Plan.Saved.executed (ok : p.Saved u) (global : ObjectId) :
    Objects.Assignment.Executes (p.actions global) p.start (.normal p.result,u) := by
  obtain ⟨h,t,_,lhs,effect,_,_,put⟩ := ok
  refine (Objects.Assignment.Env.fixed lhs).mpr ⟨t,?_,put⟩
  exact repack (effect_iff.mpr effect) rfl

theorem Plan.Saved.no_repeat (ok : p.Saved u) :
    ∃ h t, Resolves ctx p.start p.scope (.normal (some p.before),h) ∧ p.step.Done h t ∧
      (∀ other, ¬ Resolves ctx t p.scope (.normal (some p.before),other)) ∧
      Objects.Compound.Env.write ctx t p.before p.result = some (.normal (),u) := by
  obtain ⟨h,t,_,lhs,effect,changed,next,write⟩ := ok
  refine ⟨h,t,lhs,effect,?_,write⟩
  intro other attempted
  have same := Option.some.inj ((resolve_iff.mpr attempted).symm.trans (resolve_iff.mpr next))
  exact changed (Option.some.inj (Objects.Completion.normal.inj (congrArg Prod.fst same)))
end JsProof.Test262.AssignmentEnv
