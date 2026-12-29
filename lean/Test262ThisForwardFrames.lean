import Test262FunctionThisFrames
import Test262GeneratorMetaEval
import ObjectBoundForward

/-!
OrdinaryCallBindThis for sibling functions in a single pristine realm. Direct calls in this fragment supply undefined. Function.prototype.call and Function.prototype.apply use the shared dispatch with zero actual arguments. The immediately invoked bound function forwards its captured this value independently of the invoking reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisForward
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V)
open FunctionThis (initial target enter arrayArgs box global proto wrapperProto)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

inductive Method where
  | plain | call | apply | bound
  deriving Lean.ToExpr, DecidableEq

def root : V := .object (global .here)

def active := bindThis (box .here) (global .here)

def Frame (strict : Bool) (h : Store) (actual received : V) (t : Store) :=
  BindsThis (box .here) (global .here) h strict actual received t

/-- Only [[Call]] is inspected on an immediately invoked fresh bound
function. Metadata reads on the admitted target always use ordinary
data properties and a pristine Function.prototype. -/
def bind (x : V) : Objects.BoundForward.Binding := ⟨target,x,[]⟩

def dispatch (strict : Bool) (h : Store) (x : V) : Method →
    Option (Objects.Outcome DescriptorScripts.State V)
  | .plain => enter .here strict h target x []
  | .call => Objects.FunctionDispatch.run (fun _ i => i == target) arrayArgs
      (enter .here strict) h x (.call []) (.object target)
  | .apply => Objects.FunctionDispatch.run (fun _ i => i == target) arrayArgs
      (enter .here strict) h x (.apply .undef) (.object target)
  | .bound => (bind x).invoke (enter .here strict) h .undef []

theorem all_routes (strict : Bool) (h : Store) (x : V) (method : Method) :
    dispatch strict h x method = enter .here strict h target x [] := by
  cases method <;> rfl

theorem prior_receiver (strict h x other) :
    (bind x).invoke (enter .here strict) h other [] = dispatch strict h x .bound :=
  Objects.BoundForward.ignores (bind x) (enter .here strict) h other .undef []

theorem dispatch_iff :
    dispatch strict h x m = some (.normal y,t) ↔ Frame strict h x y t := by
  rw [all_routes]
  constructor
  · intro hit
    obtain ⟨⟨_,_⟩,step,last⟩ := unpack hit
    cases last
    exact bindThis_iff.mp step
  · intro step
    exact repack (bindThis_iff.mpr step) rfl

theorem Frame.unique (left : Frame strict h x y t) (right : Frame strict h x z u) :
    (y,t) = (z,u) := BindsThis.unique left right

theorem literal (m : Method) (h : Store) (x : V) :
    dispatch true h x m = some (.normal x,h) :=
  dispatch_iff.mpr .exactValue

theorem object (m : Method) (h : Store) (i : Nat) (strict : Bool) :
    dispatch strict h (.object i) m = some (.normal (.object i),h) :=
  dispatch_iff.mpr (bindThis_iff.mp Objects.ArrayCallback.object_this)

theorem nullish (m : Method) (h : Store) (nil : x = Objects.Value.undef ∨ x = .primitive .null) :
    dispatch false h x m = some (.normal root,h) := by
  rcases nil with rfl | rfl
  · exact dispatch_iff.mpr .undef
  · exact dispatch_iff.mpr .null

theorem boxed (ok : dispatch false h x m = some (.normal y,t))
    (primitive : Objects.ArrayCallback.boxable x = true) :
    ∃ i o, y = .object i ∧ Objects.Assign.wrapper (wrapperProto .here) x = some o ∧
      h.node i = none ∧ t.node i = some o ∧
      t.extra = ForwardReceiver.remember h.extra i x :=
  Objects.ArrayCallback.wrapper_fresh primitive (dispatch_iff.mp ok)

theorem contrast (caller : Bool) (m : Method) (h : Store) :
    dispatch caller h .undef .plain = some (.normal (if caller then .undef else root),h) ∧
    dispatch true h .undef m = some (.normal .undef,h) ∧
    dispatch false h .undef m = some (.normal root,h) ∧
    Objects.Value.undef ≠ root := by
  refine ⟨?_,literal ..,nullish _ _ (.inl rfl),by intro eq;cases eq⟩
  cases caller <;> rfl

end JsProof.Test262.ThisForward
