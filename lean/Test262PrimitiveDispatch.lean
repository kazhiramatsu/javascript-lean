import Test262IntrinsicVerifyLayout

/-! ECMA-262 (2025) §§7.2.3–4, 13.3.5.1.1, 13.3.6.2. The callee
has been resolved and the argument list evaluated. Propagate argument
abrupt completion before consulting the target. Both successful internal
method dispatches remain parameters. Ordinary wrapper creation installs
neither [[Call]] nor [[Construct]]. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveDispatch
open Objects
open IntrinsicVerify (Capabilities)

inductive Mode where
  | call | construct
  deriving Repr, Lean.ToExpr, DecidableEq

def capable (caps : Capabilities) (mode : Mode) : Objects.Value → Bool
  | .object i => match mode with
    | .call => caps.callable i
    | .construct => caps.constructor i
  | _ => false

theorem callable (c : Capabilities) (v : Objects.Value)
    (ok : capable c .construct v = true) : capable c .call v = true := by
  cases v with
  | object => exact c.lawful _ ok
  | _ => cases ok

def fresh (c : Capabilities) (i : ObjectId) : Capabilities where
  callable j := if j = i then false else c.callable j
  constructor j := if j = i then false else c.constructor j
  lawful j h := by
    split at h
    · cases h
    next other => rw [ite_eq_right other];exact c.lawful _ h

theorem unchanged (c : Capabilities) (diff : j ≠ i) (mode : Mode) :
    capable (fresh c i) mode (.object j) = capable c mode (.object j) := by
  cases mode <;> exact ite_eq_right diff

theorem wrapper (c : Capabilities) (i : ObjectId) (mode : Mode) :
    capable (fresh c i) mode (.object i) = false := by
  cases mode <;> exact ite_eq_left rfl

abbrev Invoke (S : Type) :=
  Mode → ObjectId → List Objects.Value → Heap S → Outcome S Objects.Value

def dispatch (c : Capabilities) (invoke : Invoke S) (mode : Mode) (v : Objects.Value)
    (args : Outcome S (List Objects.Value)) : Outcome S Objects.Value :=
  match args.1 with
  | .normal vs => match v with
    | .object i => if capable c mode v then invoke mode i vs args.2 else (.typeError,args.2)
    | _ => (.typeError,args.2)
  | .typeError => (.typeError,args.2)
  | .throwValue error => (.throwValue error,args.2)

theorem arguments_first (c : Capabilities) (invoke : Invoke S) (mode : Mode)
    (v error : Objects.Value) (h : Heap S) :
    dispatch c invoke mode v (.throwValue error,h) = (.throwValue error,h) := rfl

theorem rejected (c : Capabilities) (invoke : Invoke S) (mode : Mode) (v : Objects.Value)
    (args : List Objects.Value) (h : Heap S) (denied : capable c mode v = false) :
    dispatch c invoke mode v (.normal args,h) = (.typeError,h) := by
  cases v with
  | object i =>
    have bad : capable c mode (.object i) ≠ true := fun ok => Bool.noConfusion (denied.symm.trans ok)
    exact ite_eq_right bad
  | _ => rfl

theorem admitted (c : Capabilities) (invoke : Invoke S) (mode : Mode) (i : ObjectId)
    (args : List Objects.Value) (h : Heap S) (accepted : capable c mode (.object i) = true) :
    dispatch c invoke mode (.object i) (.normal args,h) = invoke mode i args h :=
  ite_eq_left accepted

end JsProof.Test262.PrimitiveDispatch
