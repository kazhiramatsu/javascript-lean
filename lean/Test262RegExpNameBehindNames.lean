import Test262RegExpNameBehindCall
import Test262RegExpGroupOrderRead

/-! Lookup of Object.getOwnPropertyNames occurs before literal
allocation. Enumerate after exec, including nonparticipating names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNameBehind
open Objects
open RegExpDirections (Term)
open RegExpDirectionNames (Rule)
open RegExpNames (Names)
open Values (Text Datum)
open RegExpResultProbe (namesPath)
open RegExpMatch (resolve Resolved resolved)
open RegExpGroupOrder (trace)
open RegExpGroupView (factory checkArray compared ComparedTo)
open StringScripts (World)
open Enumerate (onlyNames)

def names (p : Literal) (s : Text) (h : World) : Option (ObjectId × World) := do
  guard (resolve h namesPath)
  let (.object i,u) ← call p s h .exec | none
  let g ← RegExpShadow.ref i u
  let o ← u.node g
  Enumerate.create factory u (o.ownKeys.filterMap onlyNames)

structure Named (p : Literal) (s : Text) (h : World) (a : ObjectId) (t : World) : Prop where
  method : Resolved h namesPath
  result : ∃ i u g o, Called p s h .exec (.object i) u ∧
    RegExpShadow.Group i g u ∧ u.node g = some o ∧
    Enumerate.Created factory u (o.ownKeys.filterMap onlyNames) a t ∧
    ∀ op box, Enumerate.Enumerates (Enumerate.ordinary factory op box)
      u .names (.object g) (trace g o a t)

theorem named (ok : names p s h = some (a,t)) : Named p s h a t := by
  obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,invoke,rest⟩ := Assign.bind_some_iff.mp more
  cases v with
  | primitive | symbol => cases rest
  | object i =>
    obtain ⟨g,group,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,node,built⟩ := Assign.bind_some_iff.mp more
    refine ⟨resolved (GeneratorMeta.guarded method),
      ⟨i,u,g,o,called invoke,RegExpShadow.reference group,node,Enumerate.created built,?_⟩⟩
    intro op box
    apply Enumerate.run_iff.mp
    rw [Enumerate.names node,Enumerate.observed,built]
    rfl

end JsProof.Test262.RegExpNameBehind
