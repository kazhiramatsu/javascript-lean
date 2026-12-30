import Test262RegExpGroupOrderNames

/-! Distinguish a direct right-hand call from a previously evaluated,
let-bound left-hand operand. The helper checks the actual order. -/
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

open RegExpGroupView (expectedKeys checkArray ComparedTo compared Bound bound)

structure First where
  binding : Option String
  source : Source
  expected : List Text
  deriving Lean.ToExpr

def compareDirect (h : World) (src : Source) (ks : List Text) : Option World := do
  let (i,u) ← RegExpReferences.left h (.literal (expectedKeys ks))
  let (j,t) ← names src u
  guard (RegExpReferences.agrees t j i)
  return t

def ComparedDirect (h : World) (src : Source) (ks : List Text) (t : World) :=
  ∃ i u j, RegExpReferences.Left h (.literal (expectedKeys ks)) i u ∧
    Named src u j t ∧ RegExpReferences.Agrees t j i

theorem compared_direct (ok : compareDirect h src ks = some t) :
    ComparedDirect h src ks t := by
  unfold compareDirect at ok
  cases made : RegExpReferences.left h (.literal (expectedKeys ks)) with
  | none => rw [made] at ok;cases ok
  | some z =>
    obtain ⟨i,u⟩ := z
    rw [made] at ok
    obtain ⟨_,init,more⟩ := Assign.bind_some_iff.mp ok
    cases init
    obtain ⟨⟨j,v⟩,hit,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact ⟨i,u,j,RegExpReferences.left_done made,named hit,
      RegExpReferences.agreement (GeneratorMeta.guarded yes)⟩

def beginWith (e : Env) (h : World) : First → Option (Env × World)
  | ⟨none,src,ks⟩ => do return (e,← compareDirect h src ks)
  | ⟨some name,src,ks⟩ => do
    let (i,u) ← names src h
    let next ← e.initialize (key name) (.object i)
    return (next,← checkArray u i (expectedKeys ks))

inductive Began (e : Env) (h : World) : First → Env → World → Prop where
  | direct : ComparedDirect h src ks t → Began e h ⟨none,src,ks⟩ e t
  | saved : Named src h i u → (∀ strict, Bound strict e name i next) →
      ComparedTo u i (expectedKeys ks) t → Began e h ⟨some name,src,ks⟩ next t

theorem began (ok : beginWith e h f = some (b,t)) : Began e h f b t := by
  obtain ⟨opt,src,ks⟩ := f
  cases opt with
  | none =>
    obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .direct (compared_direct hit)
  | some name =>
    obtain ⟨⟨i,u⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,cell,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,check,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact .saved (named hit) (fun strict => bound strict cell) (compared check)

end JsProof.Test262.RegExpGroupOrder
