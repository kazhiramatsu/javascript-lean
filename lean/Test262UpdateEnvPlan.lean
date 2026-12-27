import Test262UpdateEnvRead

/-!
Resolve and read the original reference, perform ToNumeric, and retain the
owner for writing. The missing-property check runs after conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)


structure Plan where
  context : Context State
  scope : List Record
  op : Operation
  start : World

def Plan.actions (p : Plan) : Objects.Update.Actions State (Option Record) Record where
  resolve h := Objects.Compound.Env.resolve p.context h p.scope
  read := Objects.Compound.Env.read p.context
  arithmetic := Compound.arithmetic
  sum := Compound.ArithmeticNumber.sum
  write := Objects.Compound.Env.write p.context

def Plan.Prepared (p : Plan) (owner : Record) (old new : V) (w : World) : Prop :=
  ∃ s raw t,
    Objects.Compound.Env.Resolves p.context p.start p.scope (.normal (some owner),s) ∧
    p.actions.read s (some owner) = some (.normal (owner,raw),t) ∧
    Objects.Compound.Converted p.actions.arithmetic .sub t raw (.normal old,w) ∧
    Objects.Update.adjust p.actions.sum p.op.dir old = some new

def Plan.Ready (p : Plan) (owner : Record) (new : V) (w : World) : Prop :=
  ∃ old, p.Prepared owner old new w

def Plan.Executed (p : Plan) (out : Outcome State V) : Prop :=
  Objects.Update.Executes p.actions p.op p.start out

def Plan.step (p : Plan) : Option (Record × V × World) := do
  let (.normal ref,s) ← p.actions.resolve p.start | none
  let (.normal (owner,raw),t) ← p.actions.read s ref | none
  let (.normal old,w) ← Objects.Update.toNumeric p.actions t raw | none
  let new ← Objects.Update.adjust p.actions.sum p.op.dir old
  return (owner,new,w)

theorem ready_iff {p : Plan} {r : Record} {v : V} {w : World} :
    p.step = some (r,v,w) ↔ p.Ready r v w := by
  rw [Plan.step]
  constructor
  · intro ok
    obtain ⟨⟨first,s⟩,left,next⟩ := unpack ok
    cases first with
    | typeError | throwValue => cases next
    | normal ref =>
      obtain ⟨⟨second,t⟩,get,next⟩ := unpack next
      cases second with
      | typeError | throwValue => cases next
      | normal pair =>
        obtain ⟨owner,raw⟩ := pair
        obtain ⟨⟨third,u⟩,conv,next⟩ := unpack next
        cases third with
        | typeError | throwValue => cases next
        | normal old =>
          obtain ⟨new,result,done⟩ := unpack next
          cases done
          have eq := Objects.Compound.Env.retained (c := p.context) get
          cases eq
          exact ⟨_,_,_,_,Objects.Compound.Env.resolve_iff.mp left,get,
            Objects.Compound.convert_iff.mp conv,result⟩
  · rintro ⟨_,_,_,_,left,get,conv,result⟩
    exact repack (Objects.Compound.Env.resolve_iff.mpr left)
      (repack get (repack (Objects.Compound.convert_iff.mpr conv) (repack result rfl)))

theorem Plan.Ready.written {p : Plan} {r : Record} {v : V} {w t : World}
    (ok : p.Ready r v w) (set : p.actions.write w r v = some (.normal (),t)) :
    ∃ old, p.Prepared r old v w ∧ p.Executed (.normal (p.op.returned old v),t) := by
  obtain ⟨old,ready⟩ := ok
  refine ⟨old,ready,?_⟩
  obtain ⟨s,raw,u,resolved,got,conv,adj⟩ := ready
  exact Objects.Update.normal_iff.mpr
    ⟨_,_,_,_,_,_,_,_,Objects.Compound.Env.resolve_iff.mpr resolved,got,conv,adj,set,rfl⟩

theorem Plan.Ready.thrown {p : Plan} {r : Record} {v e : V} {w t : World}
    (ok : p.Ready r v w) (set : p.actions.write w r v = some (.throwValue e,t)) :
    p.Executed (.throwValue e,t) := by
  obtain ⟨old,s,raw,u,resolved,got,conv,adj⟩ := ok
  exact Objects.Update.run_iff.mp
    (Objects.Update.write_failed (Objects.Compound.Env.resolve_iff.mpr resolved)
      got (Objects.Compound.convert_iff.mpr conv) adj set)

def Plan.deleted (p : Plan) (i : ObjectId) (withScope : Bool) :
    Option (V × World) := do
  let (owner,v,t) ← p.step
  guard (decide (owner = .object i withScope))
  let .none ← search t i (.string p.context.name) t.nodes.length | none
  return (v,t)

theorem deleted_iff {p : Plan} {i : ObjectId} {mode : Bool} {v : V} {t : World} :
    p.deleted i mode = some (v,t) ↔ p.Ready (.object i mode) v t ∧
      Search t i (.string p.context.name) t.nodes.length none := by
  rw [Plan.deleted]
  constructor
  · intro ok
    obtain ⟨⟨owner,_,_⟩,one,more⟩ := unpack ok
    obtain ⟨_,eq,next⟩ := unpack more
    obtain ⟨found,gone,done⟩ := unpack next
    cases found <;> cases done
    rw [of_decide_eq_true (guarded eq)] at one
    exact ⟨ready_iff.mp one,search_iff.mpr gone⟩
  · rintro ⟨one,gone⟩
    exact repack (ready_iff.mpr one) (repack (require_eq rfl) (repack gone.run rfl))
end JsProof.Test262.UpdateEnv
