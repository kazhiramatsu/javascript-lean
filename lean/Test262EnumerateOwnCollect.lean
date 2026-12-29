import ObjectOwnDescriptorsRules
import ObjectEnumerateOrdinary
import Test262Descriptor

/-! Both projections share a single heap with the ordinary constructor
and property descriptor interpreter. Array identity includes every
entry pair created by EnumerableOwnProperties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.EnumerateOwn
open Objects DescriptorScripts

def factory : Arrays.Factory State :=
  ⟨some root,fun i s => {s with arrays := i :: s.arrays}⟩

def ops := Objects.Enumerate.ordinary factory invoke Assign.noBox

inductive Method where
  | listed (api : Objects.Enumerate.Method)
  | descriptors
  deriving Lean.ToExpr, Repr

def collect (h : Store) (i : ObjectId) (o : Object) :
    Method → Option (ObjectId × Store)
  | .listed api => do
    let out ← Objects.Enumerate.run ops h api (.object i)
    let .normal j := out.result | none
    return (j,out.heap)
  | .descriptors => some (OwnDescriptors.run root attributes h o)

inductive Projection (h : Store) (i : ObjectId) (o : Object) :
    Method → ObjectId → Store → Prop where
  | list (out : Objects.Enumerate.Trace State) :
      Objects.Enumerate.Enumerates ops h api (.object i) out →
      out.result = .normal j → Objects.Enumerate.ResultArray ops out j →
      Projection h i o (.listed api) j out.heap
  | fields : OwnDescriptors.Built root attributes h o j t →
      Projection h i o .descriptors j t

variable {h t : Store} {i j : ObjectId} {o : Object} {m : Method} {x : String}

theorem projection (ran : collect h i o m = some (j,t)) : Projection h i o m j t := by
  cases m with
  | descriptors => exact .fields (OwnDescriptors.run_iff.mp (Option.some.inj ran))
  | listed api =>
    unfold collect at ran
    obtain ⟨out,done,rest⟩ := Assign.bind_some_iff.mp ran
    have steps := Objects.Enumerate.run_iff.mp done
    cases eq : out.result with
    | normal v =>
      rw [eq] at rest
      cases rest
      exact .list out steps eq (steps.array eq)
    | typeError => rw [eq] at rest; cases rest
    | throwValue => rw [eq] at rest; cases rest

def read (h : Store) (x : String) (m : Method) : Option (ObjectId × Store) := do
  let .object i ← DescriptorScripts.lookup h x | none
  guard (DescriptorScripts.ordinary h i)
  let o ← h.node i
  collect h i o m

def Projected (h : Store) (x : String) (m : Method) (j : ObjectId) (t : Store) : Prop :=
  ∃ i o, DescriptorScripts.lookup h x = some (.object i) ∧ DescriptorScripts.ordinary h i = true ∧
    h.node i = some o ∧ Projection h i o m j t

theorem projected (ok : read h x m = some (j,t)) : Projected h x m j t := by
  unfold read at ok
  obtain ⟨v,source,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object a =>
    obtain ⟨ord,seen⟩ := guard_then.mp rest
    obtain ⟨obj,node,out⟩ := Assign.bind_some_iff.mp seen
    exact ⟨a,obj,source,ord,node,projection out⟩
  | _ => cases rest

end JsProof.Test262.EnumerateOwn
