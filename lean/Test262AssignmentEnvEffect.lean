import Test262AssignmentEnvRead

/-!
Only the first comma operand mutates the scope. Retain the exact heap
transition for a configurable deletion, an ordinary member assignment,
or the declaration-instantiation and optional initializer of direct eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open CompoundEnv (Outer property unsupported load context)

inductive Step where
  | drop (id : ObjectId) (old : V)
  | insert (id : ObjectId) (v : V)
  | declare (source : Text)

def innerWrite (id : ObjectId) (v : V) :=
  Objects.Assignment.Property.actions CompoundAccess.plain false
    (CompoundAccess.constant (.object id)) (CompoundAccess.constant (.primitive (.text CompoundEnv.x)))
    (CompoundAccess.constant v)

def installEval (h : World) (value : Option V) :=
  let declared := put h "inner" .undef
  match value with
  | none => declared
  | some v => put declared "inner" v

def Step.run (h : World) : Step → Option World
  | .drop id old => do
    let obj ← h.node id
    guard (decide (obj.own property = some (.fresh old)))
    let t := h.setNode id (obj.erase property)
    let .none ← search t id property t.nodes.length | none
    guard ((t.node id).any Object.extensible)
    return t
  | .insert id v => do
    let (.normal result,t) ← Objects.Assignment.run (innerWrite id v) h | none
    guard (decide (result = v))
    let o ← t.node id
    guard (decide (o.own property = some (.fresh v)))
    return t
  | .declare source => do
    let init ← Read.inner source
    guard (decide (load h 1 = none))
    return installEval h init

def Step.Done (h t : World) : Step → Prop
  | .drop id old => ∃ obj, h.node id = some obj ∧ obj.own property = some (.fresh old) ∧
      t = h.setNode id (obj.erase property) ∧ Search t id property t.nodes.length none ∧
      (t.node id).any Object.extensible = true
  | .insert id v =>
    Objects.Assignment.Executes (innerWrite id v) h (.normal v,t) ∧
      ∃ o, t.node id = some o ∧ o.own property = some (.fresh v)
  | .declare source =>
    ∃ init, Read.inner source = some init ∧ load h 1 = none ∧ t = installEval h init

variable {h t : World} {step : Step} {source : Text}

theorem effect_iff : step.run h = some t ↔ step.Done h t := by
  cases step with
  | drop id old =>
    rw [Step.run,Step.Done]
    constructor
    · intro ok
      obtain ⟨o,node,ok⟩ := unpack ok
      obtain ⟨_,slot,ok⟩ := unpack ok
      obtain ⟨hit,found,more⟩ := unpack ok
      cases hit with
      | some => cases more
      | none =>
        obtain ⟨_,ext,done⟩ := unpack more
        cases done
        exact ⟨o,node,of_decide_eq_true (guarded slot),rfl,search_iff.mpr found,guarded ext⟩
    · rintro ⟨_,node,slot,rfl,gone,ext⟩
      refine repack node (repack (CompoundAccess.require_eq slot)
        (repack gone.run (repack (x := ()) ?_ rfl)))
      rw [ext]; rfl
  | insert id v =>
    rw [Step.run,Step.Done]
    constructor
    · intro ok
      obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
      cases status with
      | normal value =>
        obtain ⟨_,same,ok⟩ := unpack ok
        obtain ⟨o,node,ok⟩ := unpack ok
        obtain ⟨_,slot,done⟩ := unpack ok
        cases done
        rw [of_decide_eq_true (guarded same)] at ran
        exact ⟨Objects.Assignment.run_iff.mp ran,o,node,of_decide_eq_true (guarded slot)⟩
      | _ => cases ok
    · rintro ⟨ran,_,node,slot⟩
      exact repack (Objects.Assignment.run_iff.mpr ran) (repack (CompoundAccess.require_eq rfl)
        (repack node (repack (CompoundAccess.require_eq slot) rfl)))
  | declare source =>
    rw [Step.run,Step.Done]
    constructor
    · intro ok
      obtain ⟨init,parsed,ok⟩ := unpack ok
      obtain ⟨_,fresh,done⟩ := unpack ok
      cases done
      exact ⟨init,parsed,of_decide_eq_true (guarded fresh),rfl⟩
    · rintro ⟨_,parsed,fresh,rfl⟩
      exact repack parsed (repack (CompoundAccess.require_eq fresh) rfl)

theorem declared (ok : Step.Done h t (.declare source)) :
    ∃ init, Read.inner source = some init ∧ load h 1 = none ∧
      load t 1 = some (init.getD .undef) ∧ load t 0 = load h 0 := by
  obtain ⟨init,parsed,fresh,rfl⟩ := ok
  refine ⟨_,parsed,fresh,?_⟩
  cases init <;> exact ⟨rfl,rfl⟩
end JsProof.Test262.AssignmentEnv
