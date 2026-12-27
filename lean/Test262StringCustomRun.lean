import Test262StringCustomSetup

/-! A call that throws exposes the conversion heap directly. Only
a normally completed conversion may allocate the result wrapper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringCustom
open Objects
open Objects.Strings
open StringScripts (World)
open Values (Text)

inductive Goal where
  | checks (items : List StringCreation.Test)
  | thrown (s : Text)
  deriving Lean.ToExpr

structure Program where
  base : Base
  writes : List Member
  goal : Goal
  deriving Lean.ToExpr

def binding (i : ObjectId) : StringHint.Evaluate := fun h => some (.object i,h)

def invokeNew (f : Frame) (i : ObjectId) :=
  StringHint.applyString (realm f.methods) f.heap true (binding i)

def finish (h : World) : Goal → Objects.Completion Objects.Value → Option World
  | .checks tests,.normal v => StringCreation.inspect v h tests
  | .thrown expected,.throwValue (.primitive (.text actual)) =>
    if actual = expected then some h else none
  | _,_ => none

def execute (p : Program) : Option World := do
  let (i,f) ← setup p.base p.writes
  let (result,t) ← invokeNew f i
  finish t p.goal result

def Converted (f : Frame) (i : ObjectId) :=
  let ops := (realm f.methods).ops
  Coerced ops f.heap (.object i) .string ops.codec.asText

inductive Observed (f : Frame) (i : ObjectId) : Goal → World → Prop where
  | normal : Converted f i (.normal s,h) → Creation.Boxed (realm f.methods) h s j u →
      StringCreation.Inspected (.object j) u tests w → Observed f i (.checks tests) w
  | thrown : Converted f i (.throwValue (.primitive (.text expected)),h) →
      Observed f i (.thrown expected) h

theorem caught (ok : finish t (.thrown expected) (.throwValue e) = some u) :
    e = .primitive (.text expected) ∧ t = u := by
  cases e with
  | object | symbol => cases ok
  | primitive d =>
    cases d with
    | text actual =>
      change (if actual = expected then some t else none) = some u at ok
      split at ok
      next eq => cases eq;cases ok;exact ⟨rfl,rfl⟩
      next => cases ok
    | _ => cases ok

theorem observed (ok : invokeNew f i = some (c,t)) (matched : finish t g c = some u) :
    Observed f i g u := by
  obtain ⟨_,_,_,_,get,arg,_,converted,last⟩ := StringHint.applied ok
  cases StringMutation.get_state get
  cases arg
  cases last with
  | failed => cases g <;> cases matched
  | instanceValue created =>
    cases g with
    | thrown => cases matched
    | checks => exact .normal converted created (StringCreation.inspect_iff.mp matched)
  | thrown =>
    cases g with
    | checks => cases matched
    | thrown expected =>
      obtain ⟨rfl,rfl⟩ := caught matched
      exact .thrown converted

theorem abrupt (ok : Observed f i (.thrown expected) t) :
    Creation.run (realm f.methods) f.heap true (.supplied (.object i) none) =
      some (.throwValue (.primitive (.text expected)),t) := by
  cases ok with
  | thrown conversion =>
    exact Creation.before_allocation (Creation.convert_iff.mpr
      (.string (.inl rfl) conversion))

def Verified (p : Program) :=
  ∃ i start f result t u, Created StringOverride.initial p.base i start ∧
    Installed .assignment i start p.writes f ∧
    StringHint.Applied (realm f.methods) f.heap true (binding i) (result,t) ∧
    Observed f i p.goal u

def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases complete : execute p with
  | none => rw [check,complete] at ok;cases ok
  | some u =>
    obtain ⟨⟨i,f⟩,made,rest⟩ := Assign.bind_some_iff.mp complete
    obtain ⟨_,base,writes⟩ := prepared made
    obtain ⟨⟨result,t⟩,ran,matched⟩ := Assign.bind_some_iff.mp rest
    exact ⟨i,_,f,result,t,u,base,writes,StringHint.applied ran,observed ran matched⟩

end JsProof.Test262.StringCustom
