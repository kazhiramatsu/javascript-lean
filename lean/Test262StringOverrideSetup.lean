import Test262StringOverrideRealm

/-! Save through an ordinary read, install a fresh closure by Set,
run one conversion and restore the exact saved descriptor by Set.
An abrupt conversion cannot silently continue to restoration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride
open Objects
open Objects.Strings
open StringScripts (World proto getter)
open StringCoercion (Frame)
open StringSplitOrder (Body)

inductive Family where
  | object | array | function
  deriving DecidableEq, Lean.ToExpr

def Family.id : Family → ObjectId
  | .object => 0
  | .array => 1
  | .function => 34

def Family.method : Family → ObjectId
  | .object => 3
  | .array => 4
  | .function => 37

def Family.input (k : Family) (h : World) : Option (Objects.Value × World) :=
  match k with
  | .object => some (StringScripts.fresh h (proto 0))
  | .array => StringCalls.array [] h
  | .function =>
    let (fn,_,t) := declare h
    some (.object fn,t)

theorem function_input (hit : Family.input .function h = some (v,t)) :
    ∃ i p, v = .object i ∧ Declared h i p t := by
  cases hit
  exact ⟨_,_,rfl,declared rfl⟩

theorem saved (k : Family) :
    Get getter initial k.id Conversion.toStringKey (.object k.id) 3
      (.normal (.object k.method),initial) := by cases k <;> exact get_iff.mpr rfl

def overrideField (action : Body) : StringMember.Property :=
  ⟨Conversion.toStringKey,.action action⟩

def patch (k : Family) (action : Body) : Option (Objects.Value × Frame) := do
  let (old,h) ← StringMutation.read initial k.id Conversion.toStringKey
  let t ← StringMember.steps .assignment k.id ⟨h,[]⟩ [overrideField action]
  return (old,t)

def Patched (k : Family) (action : Body) (v : Objects.Value) (f : Frame) :=
  v = .object k.method ∧ Get getter initial k.id Conversion.toStringKey (.object k.id) 3
    (.normal v,initial) ∧
  StringMember.Steps .assignment k.id ⟨initial,[]⟩ [overrideField action] f

theorem patched (hit : patch k body = some (v,f)) : Patched k body v f := by
  obtain ⟨⟨old,h⟩,read,rest⟩ := Assign.bind_some_iff.mp hit
  cases Option.some.inj (read.symm.trans (StringMutation.read_iff.mpr (saved k)))
  obtain ⟨t,write,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨rfl,saved _,StringMember.stepped write⟩

def restore (k : Family) (h : World) (old : Objects.Value) : Option World := do
  let t ← Member.write getter h k.id Conversion.toStringKey old .assignment
  let o ← t.node k.id
  guard (o.own Conversion.toStringKey = some (.data old true false true))
  return t

def Restored (k : Family) (h : World) (old : Objects.Value) (t : World) :=
  Set getter h k.id Conversion.toStringKey old (.object k.id) 3 (.normal true,t) ∧
  ∃ o, t.node k.id = some o ∧ o.own Conversion.toStringKey = some (.data old true false true)

theorem restored (hit : restore k h old = some t) : Restored k h old t := by
  obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨o,read,last⟩ := Assign.bind_some_iff.mp rest
  by_cases ok : o.own Conversion.toStringKey = some (.data old true false true)
  · simp only [guard,ok,ite_true] at last
    cases last
    cases Member.write_iff.mp write with
    | assignment set => exact ⟨set,o,read,ok⟩
  · simp only [guard,ok,ite_false] at last
    cases last

theorem back_to_original (proof : Restored k h old t) :
    Get getter t k.id Conversion.toStringKey (.object k.id) 3 (.normal old,t) := by
  obtain ⟨_,_,node,own⟩ := proof
  exact ⟨_,.own node own,.data⟩

end JsProof.Test262.StringOverride
