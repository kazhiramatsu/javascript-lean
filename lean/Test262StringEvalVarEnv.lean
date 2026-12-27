import Test262StringEvalVarInner
import ObjectGlobalBindingRules

/-! EvalDeclarationInstantiation on an otherwise empty Script lexical
environment. Direct strict eval uses its own declarative record.
A sloppy eval var creates a deletable global data property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEvalVar
open Objects
open StringScripts (World getter proto)
open PrimitiveHome (key)

def global := proto 0 [(key "String",BoxedBrand.link 35),(key "eval",BoxedBrand.link 37),
  (key "undefined",.data .undef false false false)]

def start : World :=
  let h := StringCreation.initial.setNode 36 global
  {h with nodes := h.nodes ++ [proto 34]}

theorem initial :
    Get getter start 36 (key "String") (.object 36) 3 (.normal (.object 35),start) ∧
    Get getter start 36 (key "eval") (.object 36) 3 (.normal (.object 37),start) ∧
    Get getter start 36 (key "undefined") (.object 36) 3 (.normal .undef,start) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def isolated (n : String) (target : Object) : TopLevel.Env :=
  (TopLevel.Env.mk target []).push (key n) TopLevel.Kind.variable.initial

def create (h : World) (n : String) : Option World := do
  let o ← h.node 36
  let k := key n
  guard ((o.own k).isNone && o.extensible)
  let declared := o.put k (.fresh .undef)
  let t := h.setNode 36 declared
  return t.setNode 36 (declared.put k (.fresh .undef))

def Created (h : World) (n : String) (u : World) :=
  let k := key n
  ∃ o t, h.node 36 = some o ∧ o.own k = none ∧ o.extensible = true ∧
    t = h.setNode 36 (o.put k (.fresh .undef)) ∧
    Set getter t 36 k .undef (.object 36) 1 (.normal true,u) ∧
    (∃ target, u.node 36 = some target ∧ target.own k = some (.data .undef true true true)) ∧
    Get getter u 36 k (.object 36) 1 (.normal .undef,u)

theorem created (hit : create h n = some u) : Created h n u := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp hit
  dsimp only at rest
  cases absent : o.own (key n) with
  | some => rw [absent] at rest; cases rest
  | none =>
    cases ext : o.extensible <;> rw [absent,ext] at rest <;> cases rest
    let obj := o.put (key n) (.fresh .undef)
    have made := Heap.node_setNode node obj
    have done := Heap.node_setNode made (obj.put (key n) (.fresh .undef))
    have slot : obj.own (key n) = some (.fresh .undef) := Object.own_put ..
    have final := Object.own_put obj (key n) (.fresh .undef)
    exact ⟨o,_,node,absent,ext,rfl,
      ⟨_,.own made slot,.data (.replace made slot)⟩,
      ⟨_,done,final⟩,⟨_,.own done final,.data⟩⟩

def introduce (strict : Bool) (h : World) (n : String) :=
  if strict then some h else create h n

inductive Introduced : Bool → World → String → World → Prop where
  | strict : ScopeEval.Instantiated true [] n .isolated →
      (∀ target, (isolated n target).read (.script true) (key n) = some .undef) →
      Introduced true h n h
  | sloppy : ScopeEval.Instantiated false [] n .caller →
      Created h n u → Introduced false h n u

theorem introduced (ok : introduce strict h n = some u) : Introduced strict h n u := by
  cases strict with
  | true =>
    cases ok
    exact .strict .isolated (fun _ => TopLevel.read_head ..)
  | false => exact .sloppy (ScopeEval.instantiated false [] n) (created ok)

theorem contrast (ok : introduce false h n = some u) :
    introduce true h n = some h ∧ u ≠ h := by
  obtain ⟨o,_,node,absent,_,_,_,⟨target,found,own⟩,_⟩ := created ok
  refine ⟨rfl,fun eq => ?_⟩
  subst u
  cases Option.some.inj (found.symm.trans node)
  rw [absent] at own
  cases own

end JsProof.Test262.StringEvalVar
