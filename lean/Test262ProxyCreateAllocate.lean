import Test262ProxyCreateStore

/-!
ECMA-262 (2025) §§10.5.15, 28.2.1 and 28.2.2.1. Both arguments are evaluated.
ProxyCreate tests object identity and capability without touching active slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Failure where
  | newTarget
  | primitiveTarget
  | primitiveHandler
  | notCallable
  | notConstructor
  | revoked
  deriving Repr

abbrev CreationResult := Except Failure (Entity × World)

def revokerObject : Object := GeneratorMeta.fn GeneratorMeta.functionProto "" 0

def allocate (h : World) (target handler : Entity) (cap : Shape) (form : Form) :
    Entity × World :=
  let i := h.cells.length
  match form with
  | .constructor | .call =>
    let c := Cell.start cap target handler none
    (.proxy i,{h with cells := h.cells ++ [c]})
  | .revocable | .revoker =>
    let (f,core) := h.core.fresh .builtIn revokerObject
    let c := Cell.start cap target handler (some f)
    let out := match form with
      | .revocable => Entity.record i
      | _ => Entity.revoker i
    (out,{h with core, cells := h.cells ++ [c]})

def make (s : World) (form : Form) (target handler : Option Entity) :
    Option CreationResult := do
  if let .call := form then return .error .newTarget
  let some target := target | return .error .primitiveTarget
  let some handler := handler | return .error .primitiveHandler
  let cap ← s.shape target
  return .ok (allocate s target handler cap form)

def create (s : World) (c : Creation) : Option CreationResult := do
  let t ← s.operand c.target
  let h ← s.operand c.handler
  make s c.form t h

inductive Makes (s : World) : Form → Option Entity → Option Entity → CreationResult → Prop where
  | newTarget : Makes s .call t h (.error .newTarget)
  | target : f ≠ .call → Makes s f none h (.error .primitiveTarget)
  | handler : f ≠ .call → Makes s f (some t) none (.error .primitiveHandler)
  | object : f ≠ .call → s.shape t = some cap →
    Makes s f (some t) (some h) (.ok (allocate s t h cap f))

theorem make_iff {s f t h r} : make s f t h = some r ↔ Makes s f t h r := by
  constructor
  · intro ok
    cases f with
    | call => cases ok; exact .newTarget
    | constructor | revocable | revoker =>
      cases t with
      | none => cases ok; exact .target (by intro eq; cases eq)
      | some t =>
        cases h with
        | none => cases ok; exact .handler (by intro eq; cases eq)
        | some h =>
          unfold make at ok
          obtain ⟨cap,read,ok⟩ := unpack ok
          cases ok
          exact .object (by intro eq; cases eq) read
  · intro ok
    cases ok with
    | newTarget => rfl
    | target valid | handler valid => cases ‹Form› <;> first | rfl | exact False.elim (valid rfl)
    | object valid hit =>
      cases ‹Form› with
      | call => exact False.elim (valid rfl)
      | _ => unfold make; exact repack hit rfl

def Creates (s : World) (c : Creation) (r : CreationResult) : Prop :=
  ∃ t h, s.operand c.target = some t ∧ s.operand c.handler = some h ∧ Makes s c.form t h r

theorem create_iff {s c r} : create s c = some r ↔ Creates s c r := by
  rw [create]
  constructor
  · intro ok
    obtain ⟨t,resolved,ok⟩ := unpack ok
    obtain ⟨h,rhs,ok⟩ := unpack ok
    exact ⟨_,_,resolved,rhs,make_iff.mp ok⟩
  · rintro ⟨_,_,resolved,rhs,ok⟩
    refine repack resolved ?_
    exact repack rhs (make_iff.mpr ok)

def declare (s : World) (x : String) : Init → Option World
  | .data o => do s.bind x (← s.object o)
  | .create c => do
    let .ok (v,t) ← create s c | none
    t.bind x v
end JsProof.Test262.ProxyCreate
