import Test262RegExpResultProbe

/-! Resolve Object.getOwnPropertyNames before its argument. Then
evaluate exec, read the groups dictionary and use its complete list of
own string keys, including any whose capture did not participate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpGroupOrder
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpMatch (resolve Resolved resolved)
open RegExpResultProbe (namesPath)
open RegExpGroupView (factory)
open Enumerate (onlyNames)

structure Source where
  expr : RegExpMeasured.Expr
  indexed : Bool
  deriving Lean.ToExpr

def names (src : Source) (h : World) : Option (ObjectId × World) := do
  guard (resolve h namesPath)
  let (.object i,u) ← evaluate src.expr h | none
  let j ← root src.indexed i u
  let g ← RegExpShadow.ref j u
  let o ← u.node g
  Enumerate.create factory u (o.ownKeys.filterMap onlyNames)

def trace (g : ObjectId) (o : Object) (i : ObjectId) (t : World) : Enumerate.Trace State :=
  ⟨.normal i,t,[.effect (.keys g (.normal o.ownKeys)),.array (o.ownKeys.filterMap onlyNames) i]⟩

structure Named (src : Source) (h : World) (a : ObjectId) (t : World) : Prop where
  method : Resolved h namesPath
  result : ∃ i u j g o, Evaluated src.expr h (.object i) u ∧
    Root i u src.indexed j ∧ RegExpShadow.Group j g u ∧ u.node g = some o ∧
    Enumerate.Created factory u (o.ownKeys.filterMap onlyNames) a t ∧
    ∀ call box, Enumerate.Enumerates (Enumerate.ordinary factory call box)
      u .names (.object g) (trace g o a t)

theorem named (ok : names src h = some (a,t)) : Named src h a t := by
  obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,call,more⟩ := Assign.bind_some_iff.mp more
  cases v with
  | primitive | symbol => cases more
  | object i =>
    obtain ⟨j,container,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨g,group,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨o,node,built⟩ := Assign.bind_some_iff.mp more
    refine ⟨resolved (GeneratorMeta.guarded method),
      ⟨i,u,j,g,o,evaluated call,rooted container,RegExpShadow.reference group,
        node,Enumerate.created built,?_⟩⟩
    intro op box
    apply Enumerate.run_iff.mp
    rw [Enumerate.names node,Enumerate.observed,built]
    rfl

end JsProof.Test262.RegExpGroupOrder
