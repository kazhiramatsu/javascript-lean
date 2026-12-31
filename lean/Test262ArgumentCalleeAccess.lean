import Test262ArgumentCalleeSlots

/-! Distinct invocations of the first strict function return fresh argument objects. Accessing the callee invokes the shared accessor with the second arguments object as receiver. In the ordinary function it yields the actual function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)

def first := enter base .strictOne
def second := enter first.2 .strictOne
def third := enter second.2 .sloppy

theorem caller_read : HasRead first.2 first.1 caller .undef := by
  apply get_iff.mpr; rfl'

theorem callee_throws :
    second.2.node second.1 = some (arguments .strictOne) ∧
    (arguments .strictOne).own calleeKey =
      some (.accessor (some thrower) (some thrower) false false) ∧
    ThrowerIntrinsic.call thrower (.object second.1) [] = some (.typeError,ThrowerIntrinsic.realm) ∧
    Get call second.2 second.1 calleeKey (.object second.1) 4 (.typeError,second.2) :=
  ⟨(fresh _ _).2.1,rfl,ThrowerIntrinsic.called ..,get_iff.mpr rfl⟩

theorem callee_data : HasRead third.2 third.1 calleeKey (.object Fn.sloppy.id) :=
  get_iff.mpr rfl

structure Access where
  missing : Bool
  throws : Bool
  function : Fn
  deriving Lean.ToExpr

def raised : Bool :=
  match get call second.2 second.1 calleeKey (.object second.1) 4 with
  | some (.typeError,_) => true
  | _ => false

def access (a : Access) :=
  decide (read first.2 first.1 caller = some (undefOrNull a.missing)) &&
    ((raised && a.throws) && decide (read third.2 third.1 calleeKey = some (.object a.function.id)))

def Accessed (a : Access) :=
  HasRead first.2 first.1 caller (undefOrNull a.missing) ∧
  a.throws = true ∧ Get call second.2 second.1 calleeKey (.object second.1) 4 (.typeError,second.2) ∧
  HasRead third.2 third.1 calleeKey (.object a.function.id)

theorem accessed {a} (ok : access a = true) : Accessed a := by
  obtain ⟨x,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,z⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨_,y⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨FunctionSurface.read_get (of_decide_eq_true x),y,callee_throws.2.2.2,
    FunctionSurface.read_get (of_decide_eq_true z)⟩

end JsProof.Test262.ArgumentCallee
