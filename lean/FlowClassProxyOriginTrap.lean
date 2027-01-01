import FlowClassProxyOriginDispatch

/-! Separate a call into the handler from the proxy's invariant check.
    The descriptor argument is created in the caller realm. Capturing
    it mutates the state even when the invariant check then fails. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

def commit (caller : Nat) (s : World) (e : Effect) := (e,e.commit caller s)

def result (op : Request) : V → Code Effect
  | .object _ => .blocked "expected a primitive trap result"
  | v => .read fun s => fetch (rejectPrimitive s.target v op) fun cause =>
    .done ⟨op.method,.raised cause,none⟩

theorem result_effect (caller op v s) :
    effect (result op v) s = (primitiveResult s.target op v).map (commit caller s) := by
  cases v with
  | object => rfl
  | primitive p =>
    dsimp only [result,primitiveResult]
    rw [effect]
    cases rejectPrimitive s.target (.primitive p) op <;> rfl
  | symbol id =>
    dsimp only [result,primitiveResult]
    rw [effect]
    cases rejectPrimitive s.target (.symbol id) op <;> rfl

def capture (caller : Nat) (k : Key) (d : Fields) : Code Effect :=
  .read fun before =>
  .write {before with saved := some (caller,d)} <|
  .read fun after =>
  let choice := if Integrity.Proxy.honorsDefine after.target k d then Decision.accepted
    else Decision.raised .incompatible
  .done ⟨.defineProperty,choice,some d⟩

theorem rejected_capture (caller k d) (s : World)
    (conflict : Integrity.Proxy.honorsDefine s.target k d = false) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (capture caller k d) s)
      (Flow.VM.start (.done ⟨.defineProperty,.raised .incompatible,some d⟩)
        {s with saved := some (caller,d)}) := by
  rw [Flow.Linear.trace_iff,capture,effect,effect,effect]
  dsimp only
  rw [conflict]
  rfl

def argument : Request → Nat → Code Effect
  | .apply _,2 => .done ⟨.apply,.arguments,none⟩
  | .construct,1 => .done ⟨.construct,.arguments,none⟩
  | _,_ => .blocked "not the trap argument array"

def body (caller : Nat) (op : Request) : Body → Code Effect
  | .raises => .done ⟨op.method,.raised .callback,none⟩
  | .returns v => result op v
  | .targetProperty =>
    match op with
    | .own k => .read fun s =>
      match s.target.own k with
      | some (.data v ..) => result op v
      | _ => .blocked "missing data property"
    | _ => .blocked "not an own descriptor operation"
  | .actual i => argument op i
  | .capture i =>
    match op,i with
    | .define k d,2 => capture caller k d
    | _,_ => .blocked "not the descriptor argument"

theorem body_effect (caller op b s) :
    effect (body caller op b) s = (call s.target op b).map (commit caller s) := by
  cases b with
  | raises => rfl
  | returns v => exact result_effect caller op v s
  | targetProperty =>
    cases op <;> try rfl
    case own k =>
      rw [body,effect,call]
      cases s.target.own k with
      | none => rfl
      | some d =>
        cases d with
        | data v => exact result_effect caller _ v s
        | accessor => rfl
  | actual i => cases op <;> rcases i with _|_|_|_ <;> rfl
  | capture i => cases op <;> rcases i with _|_|_|_ <;> rfl

end JsProof.Test262.ProxyOrigin.OriginFlow
