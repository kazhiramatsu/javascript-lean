import Test262ProxyCreateAllocate

/-!
An empty handler delegates zero-argument calls. For eval the absent first
argument is undefined. Invalid or revoked attempts produce explicit exceptions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Reply := Except Failure V
abbrev Transition := Reply × World

def revoked (h : World) (i : Nat) : World := {h with cells := clear h.cells i}

def revoke (s : World) (i : Nat) : Option Transition := do
  let c ← cell s.cells i
  guard c.function.isSome
  return (.ok .undef,revoked s i)

def call (s : World) : Nat → Entity → Option Transition
  | 0,_ => none
  | _+1,.revoker i => revoke s i
  | _+1,.eval | _+1,.function => some (.ok .undef,s)
  | _+1,.ctor => some (.error .newTarget,s)
  | _+1,.factory => some (.error .primitiveTarget,s)
  | n+1,.proxy i => do
    let c ← cell s.cells i
    if !c.shape.canCall then return (.error .notCallable,s)
    match c.slots with
    | none => return (.error .revoked,s)
    | some (t,.empty) => call s n t
    | _ => none
  | _+1,_ => some (.error .notCallable,s)

def construct (s : World) (v : Entity) : Option Transition := do
  let cap ← s.shape v
  if !cap.canConstruct then return (.error .notConstructor,s)
  match v with
  | .proxy i =>
    let c ← cell s.cells i
    guard c.slots.isNone
    return (.error .revoked,s)
  | _ => none

def invoke (s : World) (base : Ref) (newTarget : Bool) : Option Transition := do
  let v ← s.resolve base
  if newTarget then construct s v else call s (s.cells.length + 1) v

def read (s : World) (base : Ref) (k : Key) : Option Transition := do
  let .proxy i ← s.resolve base | none
  let c ← cell s.cells i
  match c.slots with
  | none => return (.error .revoked,s)
  | some (.data x value,.append extra) =>
    guard (decide (k = x))
    let answer : V := .primitive (.text (value ++ extra))
    guard (Proxies.honorsRead answer (some (.fresh (.primitive (.text value)))))
    return (.ok answer,s)
  | _ => none

theorem clear_twice (xs : List Cell) (i : Nat) :
    clear (clear xs i) i = clear xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero =>
      change c.revoke.revoke :: cs = c.revoke :: cs
      cases c with
      | mk _ _ _ held => cases held <;> rfl
    | succ i =>
      change c :: clear (clear cs i) i = c :: clear cs i
      rw [ih]

theorem revoke_twice {s : World} {i c} (hit : cell s.cells i = some c)
    (linked : c.function.isSome = true) :
    revoke s i = some (.ok .undef,revoked s i) ∧
      revoke (revoked s i) i = some (.ok .undef,revoked s i) := by
  have kept : c.revoke.function.isSome = true := by
    unfold Cell.revoke
    cases c.held <;> exact linked
  have now : cell (revoked s i).cells i = some c.revoke := cleared hit
  constructor
  · rw [revoke]
    refine repack hit ?_
    rw [linked]; rfl
  · rw [revoke]
    refine repack now ?_
    rw [kept]
    have stable : revoked (revoked s i) i = revoked s i := by
      unfold revoked
      dsimp only
      rw [clear_twice]
    rw [stable]
    rfl

theorem shape_preserved {s : World} {i c} (hit : cell s.cells i = some c) :
    (revoked s i).shape (.proxy i) = some c.shape := by
  rw [World.shape]
  refine repack (cleared hit) ?_
  unfold Cell.revoke
  cases c.held <;> rfl

theorem call_after_revoke {s : World} {i c} (hit : cell s.cells i = some c)
    (held : c.held = true) (callable : c.shape.canCall = true) (fuel : Nat) :
    call (revoked s i) (fuel+1) (.proxy i) = some (.error .revoked,revoked s i) := by
  rw [call]
  refine repack (cleared hit) ?_
  rw [Cell.revoke,held,ite_eq_left rfl]
  rw [callable]
  rfl
end JsProof.Test262.ProxyCreate
