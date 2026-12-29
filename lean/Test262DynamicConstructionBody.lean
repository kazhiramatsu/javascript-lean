import Test262DynamicConstructionCode

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicConstruction
open Objects
open DynamicFunction (Scalar Environment Item)
open FunctionInstance (Store Extra)
open BoundInvocation (key)

def initialEnv (c : Code) (args : List Scalar) : Environment :=
  (c.frame.binding,DynamicFunction.missing) ::
    DynamicFunction.parameters [] c.formals (args.map Item.primitive)

def atomValue (env : Environment) : Atom → Option Scalar
  | .value s => some s
  | .name x => do
    let .primitive s ← env.lookup x | none
    return s

def evaluate (env : Environment) (e : Expression) : Option Scalar := do
  let left ← atomValue env e.left
  match e.right with
  | none => return left
  | some right => DynamicFunction.plus left (← atomValue env right)

def push (c : Code) (s : Scalar) (env : Environment) : Environment :=
  (c.frame.binding,.primitive s) :: env

theorem local_read (c : Code) (s : Scalar) (env : Environment) :
    atomValue (push c s env) (.name c.frame.binding) = some s := by
  rw [atomValue,push,List.lookup_cons]
  rw [show (c.frame.binding == c.frame.binding) = true from decide_eq_true rfl]
  rfl

theorem predeclared (c : Code) (args : List Scalar) :
    atomValue (initialEnv c args) (.name c.frame.binding) = some (.literal .undef) :=
  local_read c (.literal .undef) _

def inert : Calls Extra := fun _ _ _ h => (.typeError,h)

def execute (c : Code) (args : List Scalar) : BaseCall.Body Extra := fun i h => do
  let env := initialEnv c args
  let localValue ← evaluate env c.frame.init
  let ready := push c localValue env
  let saved ← evaluate ready c.frame.stored
  let (.normal true,t) ← Objects.set inert h i (key c.frame.field)
    (.primitive saved.value) (.object i) 3 | none
  let ret ← evaluate ready c.frame.returned
  return (.normal (.primitive ret.value),t)

def Executed (c : Code) (args : List Scalar) (i : ObjectId) (h : Store)
    (out : Outcome Extra Objects.Value) : Prop :=
  ∃ init saved ret t,
    evaluate (initialEnv c args) c.frame.init = some init ∧
    evaluate (push c init (initialEnv c args)) c.frame.stored = some saved ∧
    Set inert h i (key c.frame.field) (.primitive saved.value)
      (.object i) 3 (.normal true,t) ∧
    evaluate (push c init (initialEnv c args)) c.frame.returned = some ret ∧
    out = (.normal (.primitive ret.value),t)

theorem execute_iff {c args i h out} :
    execute c args i h = some out ↔ Executed c args i h out := by
  constructor
  · intro ok
    obtain ⟨init,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,second,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨q,t⟩,effect,done⟩ := Assign.bind_some_iff.mp more
    cases q with
    | normal b =>
      cases b with
      | false => cases done
      | true =>
        obtain ⟨r,ret,eq⟩ := Assign.bind_some_iff.mp done
        cases eq
        exact ⟨init,v,r,t,first,second,set_iff.mpr effect,ret,rfl⟩
    | _ => cases done
  · rintro ⟨init,v,r,t,first,second,effect,ret,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨init,first,Assign.bind_some_iff.mpr ⟨v,second,
      Assign.bind_some_iff.mpr ⟨_,set_iff.mp effect,Assign.bind_some_iff.mpr ⟨r,ret,rfl⟩⟩⟩⟩

end JsProof.Test262.DynamicConstruction
