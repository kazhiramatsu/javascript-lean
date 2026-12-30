import Test262SmClassLabelsCheck

/-!
An ordinary configurable deletion exposes inherited data or an inherited getter without creating a new own property. The getter's this remains the child constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def remove (s : World) (x : String) : Option World := do
  let i ← lookup x s.labels
  let (.normal true,h) ← Deletion.remove s.heap i (key "name") | none
  pure {s with heap:=h}

def Deleted (s : World) (x : String) (t : World) :=
  ∃ i u, lookup x s.labels = some i ∧ Deletion.Removed s.heap i (key "name") (.normal true,u) ∧
    t = {s with heap:=u}

theorem remove_iff {s x t} : remove s x = some t ↔ Deleted s x t := by
  constructor
  · intro ok
    obtain ⟨i,ref,a⟩ := unpack ok
    obtain ⟨⟨out,h⟩,gone,done⟩ := unpack a
    cases out with
    | normal v =>
      cases v <;> cases done
      exact ⟨i,h,ref,Deletion.remove_iff.mp gone,rfl⟩
    | _ => cases done
  · rintro ⟨i,h,ref,gone,rfl⟩
    exact repack ref (repack (Deletion.remove_iff.mpr gone) rfl)

theorem revealed {h : Store} {i t c p base} (gone : Deletion.Removed h i (key "name") (.normal true,t))
    (before : h.node i = some c) (parent : c.prototype = some p) (ne : p ≠ i)
    (ancestor : h.node p = some base) :
    IntrinsicOwn.getOwnDescriptor t i 0 (key "name") = some (.normal .undef,t) ∧
    ∀ d, base.own (key "name") = some d →
      ∀ call, Get call t i (key "name") (.object i) 2 (readDescriptor call t (.object i) (some d)) := by
  obtain ⟨_,_,old,node,missing,link,_⟩ := gone.gone
  cases old.symm.trans before
  refine ⟨IntrinsicOwn.missing node missing,?_⟩
  intro d own call
  have baseNode : t.node p = some base := (gone.frame ne).1.trans ancestor
  refine ⟨_,.parent node missing (link.trans parent) (.own baseNode own),?_⟩
  cases d with
  | data => exact .data
  | accessor g _ _ _ => cases g;exact .missing;exact .getter

theorem inheritedGetter {h : Store} {i t c p base g s b v}
    (gone : Deletion.Removed h i (key "name") (.normal true,t))
    (before : h.node i = some c) (parent : c.prototype = some p) (ne : p ≠ i)
    (ancestor : h.node p = some base) (own : base.own (key "name") = some (.accessor (some g) s false true))
    (hit : returned b g = some v) :
    Get (getters b) t i (key "name") (.object i) 2 (.normal v,t) := by
  rw [← dispatch hit i t]
  exact (revealed gone before parent ne ancestor).2 _ own _

end JsProof.Test262.SmClassLabels
