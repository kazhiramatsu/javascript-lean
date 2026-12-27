import Test262ClassDescriptorReference

/-!
An evaluated method receives the base of the reference as this.
Successful assignment returns the original right-hand value while
retaining the heap returned by the setter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def finish (s : Scope) (id : ObjectId) (v : V) (h : World) (method : Bool) :
    Option (V × World) :=
  if method then normal (invoke s.calls h v (.object id)) else some (v,h)

def Finished (s : Scope) (id : ObjectId) (v : V) (h : World) (method : Bool)
    (result : V) (t : World) : Prop :=
  if method then
    ∃ fn, v = .object fn ∧ s.calls fn (.object id) [] h = (.normal result,t)
  else v = result ∧ h = t

def Expr.eval (m : Machine) : Expr → Option (V × World)
  | .slot x => do return (← ObjectBox.lookup m.heap x,m.heap)
  | .get ref method => do
    let (id,k,t) ← ref.eval m
    let (v,u) ← normal (Objects.get m.scope.calls t id k (.object id) t.nodes.length)
    finish m.scope id v u method
  | .set ref n => do
    let (id,k,t) ← ref.eval m
    let (true,u) ← normal (Objects.set m.scope.calls t id k (num n) (.object id)
      t.nodes.length) | none
    return (num n,u)

def Evaluated (m : Machine) (result : V) (t : World) : Expr → Prop
  | .slot x => ObjectBox.lookup m.heap x = some result ∧ t = m.heap
  | .get ref method =>
    ∃ id k h v u, Resolved m ref id k h ∧
      Get m.scope.calls h id k (.object id) h.nodes.length (.normal v,u) ∧
      Finished m.scope id v u method result t
  | .set ref n =>
    result = num n ∧ ∃ id k h, Resolved m ref id k h ∧
      Objects.Set m.scope.calls h id k (num n) (.object id) h.nodes.length (.normal true,t)

variable {m : Machine} {e : Expr} {result v : V} {h t : World} {s : Scope}
  {id : ObjectId} {method : Bool}

theorem finish_iff :
    finish s id v h method = some (result,t) ↔ Finished s id v h method result t := by
  cases method with
  | false =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | true =>
    rw [finish,ite_eq_left rfl,normal_iff]
    constructor
    · intro ok
      cases v with
      | object fn => exact ⟨fn,rfl,Option.some.inj ok⟩
      | _ => cases ok
    · rintro ⟨_,rfl,ran⟩
      exact congrArg some ran

theorem eval_iff :
    e.eval m = some (result,t) ↔ Evaluated m result t e := by
  cases e with
  | slot x =>
    constructor
    · intro ok
      obtain ⟨_,seen,done⟩ := unpack ok
      cases done
      exact ⟨seen,rfl⟩
    · rintro ⟨seen,rfl⟩
      exact repack seen rfl
  | get ref method =>
    constructor
    · intro ok
      obtain ⟨⟨_,_,_⟩,resolved,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,read,done⟩ := unpack ok
      exact ⟨_,_,_,_,_,resolve_iff.mp resolved,get_iff.mpr (normal_iff.mp read),
        finish_iff.mp done⟩
    · rintro ⟨_,_,_,_,_,resolved,read,done⟩
      exact repack (resolve_iff.mpr resolved) (repack (normal_iff.mpr (get_iff.mp read))
        (finish_iff.mpr done))
  | set ref n =>
    constructor
    · intro ok
      obtain ⟨⟨_,_,_⟩,resolved,ok⟩ := unpack ok
      obtain ⟨⟨b,_⟩,wrote,done⟩ := unpack ok
      cases b <;> cases done
      exact ⟨rfl,_,_,_,resolve_iff.mp resolved,set_iff.mpr (normal_iff.mp wrote)⟩
    · rintro ⟨rfl,_,_,_,resolved,wrote⟩
      exact repack (resolve_iff.mpr resolved) (repack (normal_iff.mpr (set_iff.mp wrote)) rfl)
end JsProof.Test262.ClassDescriptor
