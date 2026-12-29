import Test262ThrowerIntrinsic
import Test262ForwardReceiverTerms
import ObjectDynamicFunction

/-! The host creates a second intrinsic environment. The two dynamically
compiled functions execute in that guest realm. A call to a poison
accessor creates a TypeError in the accessor's own realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ThrowerRealm
open Objects
open Values (Text)
open ThrowType (Side)

inductive Home where
  | main | guest
  deriving Repr, DecidableEq, Lean.ToExpr

def Home.base : Home → ObjectId
  | .main => 0
  | .guest => 4

def Home.root (r : Home) := r.base
def Home.thrower (r : Home) := r.base + 1
def Home.iterator (r : Home) := r.base + 2
def Home.typeError (r : Home) := r.base + 3

theorem separate (a b : Home) : a.thrower = b.thrower ↔ a = b := by
  cases a <;> cases b <;> decide

theorem distinct_errors (a b : Home) : a.typeError = b.typeError ↔ a = b := by
  cases a <;> cases b <;> decide

inductive Frame where
  | current | first | second
  deriving Repr, Lean.ToExpr

def Frame.home : Frame → Home
  | .current => .main
  | .first | .second => .guest

def Frame.address : Frame → ObjectId
  | .current => 8
  | .first => 9
  | .second => 10

def Frame.arguments (f : Frame) : Object :=
  let r := f.home
  ArgumentScripts.withMethods true (Arguments.visible r.root []) r.thrower r.iterator

def Frame.select (f : Frame) (side : Side) : Option ObjectId := do
  ThrowType.accessor side (← f.arguments.own ArgumentScripts.calleeKey)

theorem accessor (f : Frame) (side : Side) :
    f.select side = some f.home.thrower := by
  rw [Frame.select,Frame.arguments,ArgumentScripts.own_callee]
  cases side <;> rfl

theorem shared (f g : Frame) (a b : Side) : f.select a = g.select b ↔ f.home = g.home := by
  rw [accessor,accessor,Option.some.injEq,separate]

theorem distinct_frames : Frame.first.address ≠ Frame.second.address ∧
    Frame.first.select .getter = Frame.second.select .setter :=
  ⟨by decide,(shared ..).mpr rfl⟩

-- The completion records the constructor read from a fresh TypeError,
-- the only part of the thrown value compared by assert.throws.
def invoke (id : ObjectId) : Option ObjectId :=
  if id == Home.main.thrower then some Home.main.typeError
  else if id == Home.guest.thrower then some Home.guest.typeError
  else none

theorem raises (f : Frame) (s : Side) :
    (f.select s >>= invoke) = some f.home.typeError := by
  rw [accessor]
  cases f <;> rfl

def literal : DynamicFunction.Action Home Unit Text Text :=
  fun h x => some (.ok x,h)

theorem prepared (body : Text) :
    DynamicFunction.Prepared literal literal .guest [body] (.ok ⟨[],body⟩,.guest) :=
  DynamicFunction.prepare_iff.mp rfl

def bodyTokens : BoundInvocation.Input :=
  [.str (Assignments.ascii "use strict"),.semi,.word "return",.word "arguments",.semi]

def compatible (body : Text) :=
  !body.contains 92 && !body.contains 47 && decide (ForwardReceiver.inner body = some bodyTokens)

def Compiled (body : Text) :=
  DynamicFunction.Prepared literal literal .guest [body] (.ok ⟨[],body⟩,.guest) ∧
  body.contains 92 = false ∧ body.contains 47 = false ∧
  ∃ ts, Runtime.Lex.Scanned false true (body.map Char.ofNat) ts ∧
    BoundInvocation.safeReturn ts = true ∧ ts.map Runtime.Token.lexeme = bodyTokens

theorem compiled {body : Text} (ok : compatible body = true) : Compiled body := by
  rw [compatible,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',
    decide_eq_true_eq] at ok
  exact ⟨prepared _,ok.1.1,ok.1.2,ForwardReceiver.restored ok.2⟩

end JsProof.Test262.ThrowerRealm
