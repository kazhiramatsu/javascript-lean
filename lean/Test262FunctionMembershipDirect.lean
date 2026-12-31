import Test262FunctionMembershipWorld

/-! Direct use of Function.prototype[@@hasInstance].call reaches OrdinaryHasInstance on the supplied receiver, including undefined when the argument list is empty. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

inductive Item where
  | objectCtor | functionCtor | arrayCtor | record | closure | missing | null
  deriving Lean.ToExpr

def Item.value : Item → V
  | .objectCtor => .object objCtor
  | .functionCtor => .object fnCtor
  | .arrayCtor => .object FunctionMembership.arrayCtor
  | .record => .object empty
  | .closure => .object arrow
  | .missing => .undef
  | .null => .primitive .null

structure Probe where
  receiver : Item
  value : Item
  expected : Bool
  deriving Lean.ToExpr

def answer (ops : HasInstance.Ops Unit) (h : Store) (ctor x : V) : Option Bool := do
  let (.normal b,_) ← HasInstance.run ops h ctor x | none
  return b

def Returned (ops : HasInstance.Ops Unit) (h : Store) (ctor x : V) (b : Bool) :=
  ∃ t, HasInstance.ResultOf ops h ctor x (.normal b,t)

theorem returned {ops h ctor x b} (ok : answer ops h ctor x = some b) :
    Returned ops h ctor x b := by
  obtain ⟨⟨reply,s⟩,r,end_⟩ := unpack ok
  cases reply <;> cases end_
  exact ⟨s,HasInstance.run_iff.mp r⟩

def direct (p : Probe) := answer base initial p.receiver.value p.value.value

def Direct (p : Probe) :=
  Picked initial fnCtor (key "prototype") 1 ∧ Picked initial 1 tag method ∧
    Picked initial method (key "call") 13 ∧
    Returned base initial p.receiver.value p.value.value p.expected

theorem applied {p} (hit : direct p = some p.expected) : Direct p :=
  ⟨methods.1,methods.2.1,methods.2.2.1,returned hit⟩

end JsProof.Test262.FunctionMembership
