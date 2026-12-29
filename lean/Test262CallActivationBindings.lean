import Test262ThisNest
import Test262FunctionReturnFrame
import Test262ArgumentsState

/-!
Initial values of simple formal parameters and ordinary var declarations. A missing actual argument still writes undefined. The projection never inspects an arguments object or an escaping parameter map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

def actual (args : List V) := args.head?.getD Objects.Value.undef

/-- Bind the formals from left to right. Reassigning an existing
binding and initializing a new one have the same value projection. -/
def parameters (frame : Frame) : List String → List V → Frame
  | [],_ => frame
  | name::names,vs => parameters (frame.assign name (actual vs)) names vs.tail

/-- Find the rightmost occurrence, including an occurrence whose
argument position was not supplied. -/
def latest (x : String) : List String → List V → Option V
  | [],_ => none
  | name::names,vs =>
    match latest x names vs.tail with
    | some v => some v
    | none => if name = x then some (actual vs) else none

theorem lookup (x : String) (f : Frame) (names : List String) (vs : List V) :
    (parameters f names vs).get x =
      match latest x names vs with | some v => some v | none => f.get x := by
  induction names generalizing f vs with
  | nil => rfl
  | cons y names ih =>
    rw [parameters,latest,ih]
    cases latest x names vs.tail with
    | some v => rfl
    | none =>
      dsimp only
      by_cases eq : y = x
      · subst y
        rw [ite_eq_left rfl]
        exact FunctionReturn.local_first f x _
      · rw [ite_eq_right eq]
        exact FunctionReturn.untouched _ _ _ _ (Ne.symm eq)

theorem agrees (f : Frame) (h : DescriptorScripts.Store)
    (same : f.localNames = h.extra.locals) (names : List String) (vs : List V) :
    (parameters f names vs).localNames = (ArgumentScripts.parameters h names vs).extra.locals := by
  induction names generalizing f h vs with
  | nil => exact same
  | cons x xs ih =>
    rw [parameters,ArgumentScripts.parameters]
    exact ih _ _ (congrArg (List.cons (x,actual vs)) same) _

theorem rightmost (f : Frame) (x : String) (before : List String) (vs : List V) :
    (parameters f (before ++ [x]) vs).get x = some (actual (vs.drop before.length)) := by
  induction before generalizing f vs with
  | nil =>
    rw [List.nil_append,parameters,parameters]
    exact FunctionReturn.local_first f x _
  | cons y ys ih =>
    rw [List.cons_append,parameters,ih]
    cases vs with
    | nil => simp only [List.tail_nil,List.drop_nil]
    | cons => rfl

theorem missing (f : Frame) (x : String) (before : List String) (vs : List V)
    (short : vs.length ≤ before.length) :
    (parameters f (before ++ [x]) vs).get x = some .undef := by
  rw [rightmost,List.drop_eq_nil_of_le short]
  rfl

def declareVar (f : Frame) (x : String) :=
  if (fetch x f.localNames).isSome then f else f.assign x .undef

theorem untouched {f : Frame} (same : fetch x f.localNames = some v) :
    declareVar f x = f := by rw [declareVar,same];rfl

theorem initialized {f : Frame} (noneYet : fetch x f.localNames = none) :
    (declareVar f x).get x = some .undef := by
  rw [declareVar,noneYet]
  exact FunctionReturn.local_first ..

def openFrame (strict : Bool) (names : List String) (vs : List V) :=
  parameters ⟨strict,names,vs,[],[]⟩ names vs

theorem visible (strict : Bool) (x : String) (names : List String) (vs : List V) :
    (openFrame strict names vs).get x = latest x names vs := by
  rw [openFrame,lookup]
  cases latest x names vs <;> rfl

def remove (f : Frame) (x : String) : Option (Bool × Frame) := do
  guard (!f.strict)
  let _ ← fetch x f.localNames
  pure (false,f)

theorem permanent {f : Frame} (sloppy : f.strict = false) (present : fetch x f.localNames = some v) :
    remove f x = some (false,f) ∧ f.get x = some v := by
  rw [remove,sloppy,present,Frame.get,present]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.CallActivation
