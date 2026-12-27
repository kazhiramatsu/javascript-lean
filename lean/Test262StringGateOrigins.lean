import Test262StringMutation
import Test262MethodCatch
import Test262PrimitiveConstructGate

/-! Call and construction capabilities of the intrinsic, its primitive
result and objects produced by StringCreate. StringCreate only installs
string-specific property methods. Neither [[Call]] nor [[Construct]]
comes from an object's prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGate
open Objects
open StringScripts (World)
open Values (Text)
open StringCreation (initial boxes)

inductive Origin where
  | intrinsic
  | string (construct : Bool) (s : Option Text)
  | object (s : Text)
  deriving Lean.ToExpr

inductive Kind where
  | function | primitive | wrapper
  deriving Repr, Lean.ToExpr

def arg : Option Text → StringCreation.Argument
  | none => .missing
  | some s => .value (.text s)

structure Resolved where
  role : Kind
  v : Objects.Value
  state : World

def wrapped (i : ObjectId) (h : World) : Option Resolved := do
  if i ≠ 35 ∧ StringMutation.stringSlot h i = true then
    return ⟨.wrapper,.object i,h⟩
  else none

def evaluate : Origin → Option Resolved
  | .intrinsic => do
    let (fn,t) ← StringMutation.reference initial .string
    guard (fn = .object 35)
    return ⟨.function,fn,t⟩
  | .string false s => do
    let (.normal (.primitive (.text v)),h) ← StringCreation.invoke initial ⟨false,arg s⟩ | none
    return ⟨.primitive,.primitive (.text v),h⟩
  | .string true s => do
    let (.normal (.object i),h) ← StringCreation.invoke initial ⟨true,arg s⟩ | none
    wrapped i h
  | .object s => do
    let ⟨.normal i,h,_⟩ ← Boxing.run boxes initial .construct (.primitive (.text s)) | none
    wrapped i h

inductive Produced : Origin → Resolved → Prop where
  | intrinsic : Get StringScripts.getter initial 36 (PrimitiveHome.key "String") (.object 36) 3
      (.normal (.object 35),initial) → Produced .intrinsic ⟨.function,.object 35,initial⟩
  | direct : StringCreation.Invoked initial ⟨false,arg s⟩ (.normal (.primitive (.text v)),h) →
      Produced (.string false s) ⟨.primitive,.primitive (.text v),h⟩
  | constructed : StringCreation.Invoked initial ⟨true,arg s⟩ (.normal (.object i),h) →
      i ≠ 35 → StringMutation.stringSlot h i = true →
      Produced (.string true s) ⟨.wrapper,.object i,h⟩
  | coerced : Boxing.Executes boxes initial .construct (.primitive (.text s)) ⟨.normal i,h,log⟩ →
      i ≠ 35 → StringMutation.stringSlot h i = true →
      Produced (.object s) ⟨.wrapper,.object i,h⟩

theorem wrapped_iff :
    wrapped i h = some r ↔ i ≠ 35 ∧ StringMutation.stringSlot h i = true ∧
      r = ⟨.wrapper,.object i,h⟩ := by
  rw [wrapped]
  split
  next yes =>
    constructor
    · intro ok;cases ok;exact ⟨yes.1,yes.2,rfl⟩
    · rintro ⟨_,_,rfl⟩;rfl
  next no => exact ⟨fun bad => (by cases bad),fun good => False.elim (no ⟨good.1,good.2.1⟩)⟩

theorem produced (ok : evaluate x = some r) : Produced x r := by
  cases x with
  | intrinsic =>
    change some (Resolved.mk .function (.object 35) initial) = some r at ok
    cases ok;exact .intrinsic StringCreation.linkage.1
  | string mode s =>
    cases mode with
    | false =>
      obtain ⟨⟨c,t⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | throwValue | typeError => cases last
      | normal v =>
        cases v with
        | object | symbol => cases last
        | primitive d =>
          cases d <;> cases last
          exact .direct (StringCreation.invoke_iff.mp ran)
    | true =>
      obtain ⟨⟨c,t⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | throwValue | typeError => cases last
      | normal v =>
        cases v with
        | primitive | symbol => cases last
        | object i =>
          obtain ⟨diff,slot,rfl⟩ := wrapped_iff.mp last
          exact .constructed (StringCreation.invoke_iff.mp ran) diff slot
  | object s =>
    obtain ⟨⟨c,h,log⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | throwValue | typeError => cases last
    | normal i =>
      obtain ⟨diff,slot,rfl⟩ := wrapped_iff.mp last
      exact .coerced (Boxing.run_iff.mp ran) diff slot

end JsProof.Test262.StringGate
