import Test262CompletionsValue

/-!
ECMA-262 edition 16 §§7.4.11 and 14.7.5.7. Model return lookup
and invocation separately. Pending exceptions dominate close failures
even though both operations still have their normal observable effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
abbrev Scalar := Completions.Scalar
abbrev Text := Values.Text

inductive Fault where
  | ordinary
  | custom
  | typeError
  | test (message : Option Text)
  | thrownRecord (name : Text)
  | thrownNumber (n : Nat)
  deriving DecidableEq, Lean.ToExpr

/-- Only normal, break and continue can have an empty value slot here. -/
inductive Exit where
  | normal (slot : Option Scalar)
  | stop (target : Option String) (slot : Option Scalar)
  | next (target : Option String) (slot : Option Scalar)
  | leave (v : Scalar)
  | raised (error : Fault)
  deriving DecidableEq, Lean.ToExpr

def blank := Exit.normal none

def Exit.fill (e : Exit) (slot : Option Scalar) : Exit :=
  match e with
  | .normal none => .normal slot
  | .stop t none => .stop t slot
  | .next t none => .next t slot
  | other => other

def Exit.continues (e : Exit) (labels : List String) : Bool :=
  match e with
  | .normal _ | .next none _ => true
  | .next (some l) _ => labels.contains l
  | _ => false

def Exit.carried (e : Exit) (current : Scalar) : Scalar :=
  match e with
  | .normal (some v) | .next _ (some v) => v
  | _ => current

/-- Completion of the enclosing BreakableStatement. Label resolution
belongs to the client's enclosing context. -/
def Exit.finish : Exit → Exit
  | .stop none v => .normal (some (v.getD .undef))
  | other => other

/-- ReturnMethod models the result of GetMethod, including its effects.
A missing or null property is absent. A noncallable value fails the
IsCallable check before any call can take place. -/
inductive ReturnMethod where
  | absent
  | nonCallable
  | getterThrows (error : Fault)
  | callable
  deriving DecidableEq, Lean.ToExpr

inductive ReturnResult where
  | object
  | primitive
  | thrown (error : Fault)
  deriving DecidableEq, Lean.ToExpr

structure Cleanup (S : Type) where
  get : S → ReturnMethod × S
  call : S → ReturnResult × S

def prefer (pending : Exit) (other : Fault) : Exit :=
  match pending with
  | .raised _ => pending
  | _ => .raised other

def resolve (pending : Exit) : ReturnResult → Exit
  | .object => pending
  | .primitive => prefer pending .typeError
  | .thrown e => prefer pending e

variable {S : Type}

def Cleanup.close (c : Cleanup S) (pending : Exit) (s : S) : Exit × S :=
  match c.get s with
  | (.absent,t) => (pending,t)
  | (.getterThrows e,t) => (prefer pending e,t)
  | (.nonCallable,t) => (prefer pending .typeError,t)
  | (.callable,t) => let (result,u) := c.call t; (resolve pending result,u)

theorem absent {c : Cleanup S} {s t} (pending)
    (noneFound : c.get s = (.absent,t)) : c.close pending s = (pending,t) := by
  rw [Cleanup.close,noneFound]

theorem accessor_error {c : Cleanup S} {s t e} (pending)
    (get : c.get s = (.getterThrows e,t)) :
    c.close pending s = (prefer pending e,t) := by
  rw [Cleanup.close,get]

theorem non_callable {c : Cleanup S} {s t} (pending)
    (get : c.get s = (.nonCallable,t)) :
    c.close pending s = (prefer pending .typeError,t) := by
  rw [Cleanup.close,get]

theorem call_after_get {c : Cleanup S} {s t u result} (pending)
    (get : c.get s = (.callable,t)) (call : c.call t = (result,u)) :
    c.close pending s = (resolve pending result,u) := by
  rw [Cleanup.close,get]
  change (resolve pending (c.call t).1,(c.call t).2) = _
  rw [call]

/-- State changes from both GetMethod and Call survive suppression. -/
theorem pending_throw (c : Cleanup S) (s : S) (reason : Fault) :
    c.close (.raised reason) s =
      (.raised reason,match c.get s with
        | (.callable,t) => (c.call t).2
        | (_,t) => t) := by
  rw [Cleanup.close]
  cases c.get s with
  | mk action t =>
    cases action with
    | callable =>
      change (resolve (.raised reason) (c.call t).1,(c.call t).2) =
        (.raised reason,(c.call t).2)
      cases (c.call t).1 <;> rfl
    | _ => rfl

theorem close_frame (c : Cleanup S) (s : S) (a b : Exit) :
    (c.close a s).2 = (c.close b s).2 := by
  rw [Cleanup.close,Cleanup.close]
  cases c.get s with
  | mk action t => cases action <;> rfl

theorem outer_continue {name : String} (v : Option Scalar) :
    (Exit.next (some name) v).continues [] = false := rfl

end JsProof.Test262.ForOf
