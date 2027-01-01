import FlowClassProxyNewMake

/-! Forward calls through each live transparent layer. Shape checks
    precede revocation checks. The read trap separately verifies
    the invariant after computing the proposed result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def release (i : Nat) : Code Reply :=
  (lookupCell i).bind fun c =>
  insist c.function.isSome <|
  .read fun s => .write (revoked s i) (.done (.ok .undef))

theorem released (i s) : effect (release i) s = revoke s i := by
  rw [release,revoke]
  apply (lookup_cell i s).then_do
  intro c
  cases c.function.isSome <;> rfl

def applyFunction : Nat → Entity → Code Reply
  | 0,_ => .blocked "forwarding depth exceeded"
  | _+1,.revoker i => release i
  | _+1,.eval | _+1,.function => .done (.ok .undef)
  | _+1,.ctor => .done (.error .newTarget)
  | _+1,.factory => .done (.error .primitiveTarget)
  | n+1,.proxy i =>
    (lookupCell i).bind fun c =>
    if !c.shape.canCall then .done (.error .notCallable)
    else match c.slots with
    | none => .done (.error .revoked)
    | some (t,.empty) => applyFunction n t
    | _ => .blocked "unsupported call trap"
  | _+1,_ => .done (.error .notCallable)

theorem call_effect (fuel v s) :
    effect (applyFunction fuel v) s = call s fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | revoker i => exact released i s
    | proxy i =>
      rw [applyFunction,call]
      apply (lookup_cell i s).then_do
      intro c
      cases c.shape.canCall with
      | false => rfl
      | true =>
        cases c.slots with
        | none => rfl
        | some p =>
          rcases p with ⟨t,h⟩
          cases h with
          | empty => exact ih t
          | _ => rfl
    | _ => rfl

def asConstructor (v : Entity) : Code Reply :=
  (shape v).bind fun cap =>
  if !cap.canConstruct then .done (.error .notConstructor)
  else match v with
  | .proxy i => (lookupCell i).bind fun c =>
    insist c.slots.isNone (.done (.error .revoked))
  | _ => .blocked "live constructor outside this fragment"

theorem construct_effect (v s) :
    effect (asConstructor v) s = construct s v := by
  unfold asConstructor construct
  apply (shape_effect v s).then_do
  intro cap
  cases cap.canConstruct with
  | false => rfl
  | true =>
    cases v with
    | proxy i =>
      apply (lookup_cell i s).then_do
      intro c
      cases c.slots.isNone <;> rfl
    | _ => rfl

def invokeRef (r : Ref) (newTarget : Bool) : Code Reply :=
  (resolve r).bind fun v =>
  if newTarget then asConstructor v
  else .read fun s => applyFunction (s.cells.length + 1) v

theorem invoke_effect (r newTarget s) :
    effect (invokeRef r newTarget) s = invoke s r newTarget := by
  rw [invokeRef,invoke]
  apply (resolved r s).then_do
  intro v
  cases newTarget with
  | true => exact construct_effect ..
  | false => exact call_effect (s.cells.length+1) v s

def readTarget (k : Key) (c : Cell) : Code Reply :=
  match c.slots with
  | none => .done (.error .revoked)
  | some (.data x old,.append extra) =>
    insist (decide (k = x)) <|
    let v : V := .primitive (.text (old ++ extra))
    insist (Proxies.honorsRead v (some (.fresh (.primitive (.text old))))) (.done (.ok v))
  | _ => .blocked "unsupported property trap"

def load (r : Ref) (k : Key) : Code Reply :=
  (resolve r).bind fun
    | .proxy i => (lookupCell i).bind (readTarget k)
    | _ => .blocked "proxy expected"

theorem load_effect (r k s) : effect (load r k) s = read s r k := by
  rw [load,read]
  apply (resolved r s).then_do
  intro v
  cases v with
  | proxy i =>
    apply (lookup_cell i s).then_do
    intro c
    rw [readTarget]
    cases c.slots with
    | none => rfl
    | some p =>
      rcases p with ⟨target,handler⟩
      cases target with
      | data x old =>
        cases handler with
        | append extra =>
          dsimp only
          cases decide (k = x) with
          | false => rfl
          | true =>
            cases Proxies.honorsRead (.primitive (.text (old ++ extra)))
              (some (.fresh (.primitive (.text old)))) <;> rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

end JsProof.Test262.ProxyCreate.NewFlow
