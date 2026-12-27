import Test262CompoundEnvRealm

/-!
Require normal resolution, read, RHS and operator. Keep the resulting
reference for the write. Deletion examples additionally demand
absence of the original property immediately before PutValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)

abbrev RHS := World → Option Text → Option (Outcome State V)

structure Plan where
  context : Context State
  scope : List Record
  op : Binary
  rhs : RHS
  start : World

def Plan.actions (p : Plan) := Objects.Compound.Env.actions p.context p.scope p.rhs applyOp

def Plan.step (p : Plan) : Option (Record × V × World) := do
  let (.normal ref,s) ← p.actions.resolve p.start | none
  let (.normal (owner,old),t) ← p.actions.read s ref | none
  let (.normal arg,u) ← p.actions.rhs t none | none
  let (.normal value,w) ← p.actions.apply u p.op old arg | none
  return (owner,value,w)

def Plan.Ready (p : Plan) (owner : Record) (v : V) (w : World) : Prop :=
  ∃ s old t arg u,
    Objects.Compound.Env.Resolves p.context p.start p.scope (.normal (some owner),s) ∧
    p.actions.read s (some owner) = some (.normal (owner,old),t) ∧
    p.rhs t none = some (.normal arg,u) ∧ applyOp u p.op old arg = some (.normal v,w)

def Plan.Executed (p : Plan) (out : Outcome State V) : Prop :=
  Objects.Compound.Executes p.actions (.binary p.op) p.start out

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
        obtain ⟨owner,old⟩ := pair
        obtain ⟨⟨third,u⟩,right,next⟩ := unpack next
        cases third with
        | typeError | throwValue => cases next
        | normal arg =>
          obtain ⟨⟨fourth,z⟩,result,done⟩ := unpack next
          cases fourth <;> cases done
          have eq := Objects.Compound.Env.retained (c := p.context) get
          cases eq
          exact ⟨_,_,_,_,_,Objects.Compound.Env.resolve_iff.mp left,get,right,result⟩
  · rintro ⟨s,old,t,arg,u,left,get,right,result⟩
    exact repack (Objects.Compound.Env.resolve_iff.mpr left)
      (repack get (repack right (repack result rfl)))

theorem Plan.Ready.written {p : Plan} {r : Record} {v : V} {w t : World}
    (ok : p.Ready r v w) (set : p.actions.write w r v = some (.normal (),t)) :
    p.Executed (.normal v,t) := by
  obtain ⟨s,old,y,arg,z,l,get,rhs,op⟩ := ok
  exact Objects.Compound.binary_iff.mpr
    ⟨_,s,_,old,y,arg,z,w,Objects.Compound.Env.resolve_iff.mpr l,get,rhs,op,set⟩

theorem Plan.Ready.thrown {p : Plan} {r : Record} {v e : V} {w t : World}
    (ok : p.Ready r v w) (set : p.actions.write w r v = some (.throwValue e,t)) :
    p.Executed (.throwValue e,t) := by
  obtain ⟨s,old,y,arg,z,l,get,rhs,op⟩ := ok
  exact .normal (Objects.Compound.Env.resolve_iff.mpr l)
    (.normal get (.eval rfl (.normal rhs (.normal op (.thrown set)))))

def Plan.deleted (p : Plan) (i : ObjectId) (withScope : Bool) :
    Option (V × World) := do
  let (owner,v,t) ← p.step
  guard (decide (owner = .object i withScope))
  let .none ← search t i (.string p.context.name) t.nodes.length | none
  return (v,t)

theorem require_eq {A : Type} {x y : A} [Decidable (x = y)] (ok : x = y) :
    (guard (decide (x = y)) : Option Unit) = some () := by
  rw [decide_eq_true ok]; rfl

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
end JsProof.Test262.CompoundEnv
