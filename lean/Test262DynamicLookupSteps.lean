import Test262DynamicLookupCall

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open Objects
open DescriptorScripts (V)
open Values (Text Datum)
open BoundInvocation (key)

inductive Receiver where
  | current | literal (d : Datum) | variable (x : String)
  deriving Repr, Lean.ToExpr

def Receiver.eval (h : World) : Receiver → Option V
  | .current => some ((TopLevel.Goal.script false).thisValue globalId)
  | .literal d => some (.primitive d)
  | .variable x => (peek h globalId x).join

abbrev Fields := List (String × Datum)

def record (xs : Fields) : Object :=
  { properties := xs.map fun (k,d) => (key k,Descriptor.data (.primitive d) true true true) }

inductive Term where
  | basic (r : Receiver)
  | make (r : Receiver) (src : Text)
  | literal (fields : Fields)
  | run (x : String)
  deriving Repr, Lean.ToExpr

def normal : Option (Outcome State V) → Option (V × World)
  | some (.normal v,t) => some (v,t)
  | _ => none

def calculate (h : World) : Term → Option (V × World)
  | .basic r => do return (← r.eval h,h)
  | .make r src => do normal (factory h (← r.eval h) src)
  | .literal fields =>
    let (i,t) := h.allocate (record fields)
    some (.object i,t)
  | .run name => normal (call h name)

inductive Produced (h : World) : Term → V → World → Prop where
  | basic : r.eval h = some v → Produced h (.basic r) v h
  | make : r.eval h = some v → Created h v src fn t → Produced h (.make r src) fn t
  | literal : Produced h (.literal xs) (.object (h.allocate (record xs)).1)
      (h.allocate (record xs)).2
  | run : Called h name (.normal v,t) → Produced h (.run name) v t

theorem normal_iff {r v t} : normal r = some (v,t) ↔ r = some (.normal v,t) := by
  constructor
  · intro eq
    cases r with
    | none => cases eq
    | some out =>
      rcases out with ⟨q,u⟩
      cases q <;> cases eq; rfl
  · intro eq; rw [eq]; rfl

theorem calculate_iff {h e v t} : calculate h e = some (v,t) ↔ Produced h e v t := by
  constructor
  · intro ok
    cases e with
    | basic r =>
      obtain ⟨y,step,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .basic step
    | make r src =>
      obtain ⟨y,step,done⟩ := Assign.bind_some_iff.mp ok
      exact .make step (factory_iff.mp (normal_iff.mp done))
    | literal fields => cases ok; exact .literal
    | run name => exact .run (call_iff.mp (normal_iff.mp ok))
  · intro proof
    cases proof with
    | basic resolved => rw [calculate,resolved]; rfl
    | make resolved created =>
      rw [calculate,resolved]
      exact normal_iff.mpr (factory_iff.mpr created)
    | literal => rfl
    | run called => exact normal_iff.mpr (call_iff.mpr called)

inductive Statement where
  | variable (name : String) (init : Term)
  | property (name : String) (d : Datum)
  | same (e : Term) (d : Datum)
  | catches (name : String)
  | unless (key : String) (expected : Text) (other field : String)
  deriving Repr, Lean.ToExpr

-- A textual comparison has the same result under SameValue and strict
-- equality, even if the other operand is a number or an object. The
-- second conjunct is read only when the first compared unequal.
def unlessUndefined (h : World) (k : String) (expected : Text) (name field : String) :
    Option World := do
  let left ← access h globalId k
  if Properties.same left (.primitive (.text expected)) then return h
  let some (.object i) ← peek h globalId name | none
  let right ← access h i field
  guard (!Properties.same right .undef)
  return h

def mustThrow (h : World) (name : String) : Option World := do
  let (.throwValue e,t) ← call h name | none
  caught t e

def step (h : World) : Statement → Option World
  | .variable x e => do
    let (v,u) ← calculate h e
    assignVar u x v
  | .property x d => property h x (.primitive d)
  | .same e d => do
    let (v,u) ← calculate h e
    guard (Properties.same v (.primitive d))
    return u
  | .catches name => mustThrow h name
  | .unless k expected name field => unlessUndefined h k expected name field

end JsProof.Test262.DynamicLookup
