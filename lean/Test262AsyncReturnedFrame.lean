import Test262AsyncReturnedSyntax
import Test262AsyncPromise

/-!
An async ordinary function creates a new arguments record even when called with no actuals. A lexical-this async arrow walks to the defining frame for arguments and new.target. The outer formal x is captured in either case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

structure Frame where
  identity : Nat
  supplied : List Datum
  newTarget : Option Nat
  deriving Repr

def Frame.x (f : Frame) : Datum := f.supplied.head?.getD .undef

def Body.local (c : Body) (parent : Frame) (next : Nat) : Frame :=
  if c.arrow then parent else ⟨next,[],none⟩

def Body.invoke (c : Body) (parent : Frame) (next : Nat) : Async.Value :=
  let own := c.local parent next
  match c.projection with
  | .parameter => .scalar parent.x
  | .sameArguments => .scalar (.flag (parent.identity == own.identity))
  | .newTarget => match own.newTarget with
    | none => .scalar .undef
    | some id => .object id

def Body.result (c : Body) (arg : Datum) : Datum :=
  match c.projection with
  | .parameter => arg
  | .sameArguments => .flag c.arrow
  | .newTarget => .undef

theorem Body.receiver (c : Body) (parent : Frame) (next : Nat) :
    (c.local parent next).newTarget = if c.arrow then parent.newTarget else none := by
  rcases c with ⟨a,_⟩
  cases a <;> rfl

theorem Body.argument_identity (c : Body) (parent : Frame) (next : Nat)
    (fresh : parent.identity ≠ next) :
    (parent.identity == (c.local parent next).identity) = c.arrow := by
  rcases c with ⟨a,x⟩
  cases a with
  | true => exact Nat.beq_refl _
  | false =>
    change (parent.identity == next) = false
    cases ok : parent.identity == next
    · rfl
    · exact False.elim (fresh (Nat.eq_of_beq_eq_true ok))

theorem Body.returned (c : Body) (parent : Frame) (next : Nat)
    (fresh : parent.identity ≠ next) (ordinary : parent.newTarget = none) :
    c.invoke parent next = .scalar (c.result parent.x) := by
  have eq := c.argument_identity parent next fresh
  have target := c.receiver parent next
  rw [ordinary] at target
  have plain : (c.local parent next).newTarget = none := by
    rw [target]; cases c.arrow <;> rfl
  unfold invoke result
  dsimp only
  rw [eq,plain]
  cases c.projection <;> rfl

structure Closure where
  body : Body
  parent : Frame
  deriving Repr

def Closure.invoke (c : Closure) := c.body.invoke c.parent (c.parent.identity + 1)

theorem Closure.outcome (c : Closure) (call : c.parent.newTarget = none) :
    c.invoke = .scalar (c.body.result c.parent.x) :=
  c.body.returned _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)) call

end JsProof.Test262.AsyncReturned
