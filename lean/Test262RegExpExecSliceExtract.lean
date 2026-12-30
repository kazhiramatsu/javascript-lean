import Test262RegExpExecSliceExec
import Test262RegExpGroupViewArrays
import ObjectArrayDescriptor

/-! Evaluate the conditional over the actual exec answer. On the
object arm create the array before either member read, perform two
CreateDataPropertyOrThrow operations in order, and preserve the final
heap for the assertion and subsequent calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open StringScripts (getter)
open RegExpGroupView (factory)
open RegExpCore (AnswerId)
open RegExpUnit (external indexKey)
open Objects.Properties (truthy)

def appendRead (h : World) (src dest : ObjectId) (field : Key) (index : Nat) : Option World := do
  let (v,t) ← StringMutation.read h src field
  let o ← t.node dest
  let (n,w) ← Arrays.lengthOf o
  let obj ← Arrays.element o n w (Assign.indexKey index) (.full (.fresh v))
  return t.setNode dest obj

def Appended (h : World) (src dest : ObjectId) (field : Key) (index : Nat) (u : World) :=
  ∃ v t o n w obj, Get getter h src field (.object src) 3 (.normal v,t) ∧
    t.node dest = some o ∧ Arrays.lengthOf o = some (n,w) ∧
    Arrays.Element o n w (Assign.indexKey index) (.full (.fresh v)) obj ∧
    u = t.setNode dest obj

theorem appended (ok : appendRead h src dest field index = some u) :
    Appended h src dest field index u := by
  obtain ⟨⟨v,t⟩,get,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨n,w⟩,len,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨obj,put,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨v,t,o,n,w,obj,StringMutation.read_iff.mp get,node,len,Arrays.element_iff.mp put,
    (Option.some.inj done).symm⟩

def project (h : World) : AnswerId → Option (AnswerId × World)
  | none => some (none,h)
  | some i => do
    let (a,t) ← Enumerate.create factory h []
    let u ← appendRead t i a (Assign.indexKey 0) 0
    let v ← appendRead u i a indexKey 1
    return (some a,v)

inductive Projected (h : World) : AnswerId → AnswerId → World → Prop where
  | empty : truthy (external none) = false → Projected h none none h
  | object : truthy (external (some i)) = true → Enumerate.Created factory h [] a t →
      Appended t i a (Assign.indexKey 0) 0 u → Appended u i a indexKey 1 v →
      Projected h (some i) (some a) v

theorem projected (ok : project h r = some (a,t)) : Projected h r a t := by
  cases r with
  | none => cases ok;exact .empty rfl
  | some i =>
    rw [project] at ok
    obtain ⟨⟨j,u⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,second,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .object rfl (Enumerate.created created) (appended first) (appended second)

end JsProof.Test262.RegExpExecSlice
