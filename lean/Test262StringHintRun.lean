import Test262StringHintCall

/-! Direct String conversions, repeatable var initializers and the
two supported catch continuations. The normal arm uses strict equality.
The TypeError arm requires the conversion itself to throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringHint
open Objects
open Values (Text)
open StringCoercion (Frame)

inductive Expected where
  | normal (text : Text)
  | typeError
  deriving Lean.ToExpr

inductive Action where
  | declare (name : String) (entries : StringSplitOrder.Entries)
  | compare (a : Argument) (expected : Expected)
  deriving Lean.ToExpr

abbrev Program := List Action

def select : Expected → Objects.Completion Objects.Value → Bool
  | .normal s,.normal v => StringCreation.strictText s v
  | .typeError,.typeError => true
  | _,_ => false

def correct (e : Expected) : Objects.Completion Objects.Value → Prop
  | .normal v => ∃ s, e = .normal s ∧ StringCreation.strictText s v = true
  | .typeError => e = .typeError ∧ MethodFacts.Instance 4 2 true
  | .throwValue _ => False

theorem selected (ok : select e c = true) : correct e c := by
  cases e with
  | normal s =>
    cases c with
    | normal v => exact ⟨s,rfl,ok⟩
    | typeError | throwValue => cases ok
  | typeError =>
    cases c with
    | typeError => exact ⟨rfl,MethodFacts.native_instance⟩
    | normal | throwValue => cases ok

def step (f : Frame) : Action → Option Frame
  | .declare name fields => StringCoercion.declare f (.literal name fields)
  | .compare a e => do
    let (c,h) ← invoke f a
    if select e c then return ⟨h,f.methods⟩ else none

inductive Step (f : Frame) : Action → Frame → Prop where
  | declare : StringCoercion.Declared f (.literal name fields) t →
      Step f (.declare name fields) t
  | compare : Prepared f.heap x v u →
      Conversion.Exotic.Converts (realm f).ops.conversion (realm f).ops.toPrimitive
        u (some .string) v intermediate →
      Applied (realm f) f.heap false (fun h => prepare h x) (c,t) →
      correct e c → Step f (.compare x e) ⟨t,f.methods⟩

theorem stepped (ok : step f x = some t) : Step f x t := by
  cases x with
  | declare => exact .declare (StringCoercion.declared ok)
  | compare a e =>
    obtain ⟨⟨c,h⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    dsimp only at last
    split at last
    next yes =>
      cases last
      obtain ⟨_,_,_,preparedArg,conversion,called⟩ := invoked hit
      exact .compare preparedArg conversion called (selected yes)
    next => cases last

def execute (f : Frame) : Program → Option Frame
  | [] => some f
  | a :: rest => (step f a).bind fun t => execute t rest

inductive Runs : Frame → Program → Frame → Prop where
  | done : Runs f [] f
  | more : Step f a t → Runs t rest u → Runs f (a :: rest) u

theorem ran (ok : execute f xs = some t) : Runs f xs t := by
  induction xs generalizing f with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih tail)

def Verified (p : Program) := ∃ t, Runs initial p t
def check (p : Program) := (execute initial p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute initial p with
  | none => rw [check,hit] at ok;cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.StringHint
