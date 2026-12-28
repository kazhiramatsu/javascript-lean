import Test262RegExpAttributesObserve

/-! Extend the named script action trace with partial descriptors,
identity assertions, typeof checks and well-known symbol assignments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAttributes
open Values (Text)
open RegExpClosures (Frame Body Request)

inductive Statement where
  | standard (s : RegExpClosures.Statement)
  | define (ref : String) (k : Objects.Key) (attr : Attribute)
  | typeOf (ref : String) (expected : Text)
  | same (r : Request) (ref : String)
  | symbol (ref : String)
  | cursor (ref : String) (b : Body)
  deriving Lean.ToExpr

abbrev Program := List Statement

def step (x : Frame) : Statement → Option Frame
  | .standard s => RegExpClosures.step label RegExpNamed.run x s
  | .define ref k attr => define x ref k attr
  | .typeOf ref want => if present x ref want then some x else none
  | .same r ref => same x r ref
  | .symbol ref => symbol x ref
  | .cursor ref b => install x ref b

inductive Step (x : Frame) : Statement → Frame → Prop where
  | standard : RegExpClosures.Step label RegExpNamed.relation x s y → Step x (.standard s) y
  | define : Defined x ref k attr y → Step x (.define ref k attr) y
  | typeOf : Present x ref want → Step x (.typeOf ref want) x
  | same : Same x r ref y → Step x (.same r ref) y
  | symbol : RegExpClosures.localVar x.heap ref = some old → RegExpMatch.Resolved x.heap label.name →
      RegExpClosures.localVar y.heap ref = some (.symbol label.symbol.id) →
      y = {x with heap := RegExpClosures.write x.heap ref (.symbol label.symbol.id)} →
      Step x (.symbol ref) y
  | cursor : Installed x ref b y → Step x (.cursor ref b) y

theorem stepped (ok : step x s = some y) : Step x s y := by
  cases s with
  | standard => exact .standard (RegExpClosures.stepped RegExpNamed.sound ok)
  | define => exact .define (defined ok)
  | typeOf =>
    rw [step] at ok
    split at ok
    next yes => cases ok;exact .typeOf (present_iff.mp yes)
    next => cases ok
  | same => exact .same (compared ok)
  | symbol ref =>
    rw [step] at ok
    obtain ⟨⟨old,prior⟩,known,read⟩ := assigned ok
    refine .symbol prior known read ?_
    rw [symbol,prior] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    rw [ite_eq_left (resolved_iff.mpr known)] at ok
    exact (Option.some.inj ok).symm
  | cursor => exact .cursor (stored ok)

def run : Frame → Program → Option Frame
  | x,[] => some x
  | x,s :: rest => (step x s).bind fun y => run y rest

inductive Script : Frame → Program → Frame → Prop where
  | nil : Script x [] x
  | cons : Step x s t → Script t rest y → Script x (s :: rest) y

theorem executed (ok : run x p = some y) : Script x p y := by
  induction p generalizing x with
  | nil => cases ok;exact .nil
  | cons s rest ih =>
    rw [run] at ok
    obtain ⟨t,first,last⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ y, Script initial p y

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run initial p with
  | none => rw [check,hit] at ok;cases ok
  | some y => exact ⟨y,executed hit⟩

end JsProof.Test262.RegExpAttributes
