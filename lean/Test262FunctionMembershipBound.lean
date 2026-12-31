import Test262FunctionMembershipConstruct
import ObjectBoundForward

/-! Record BoundTargetFunction separately from BoundThis. Calling bind on the first wrapper with the second wrapper as receiver does not install the second wrapper as its target. -/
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

def binding : ObjectId → Option BoundForward.Binding
  | 16 => some ⟨localFn,.object holder,[]⟩
  | 17 => some ⟨16,.object holder,[]⟩
  | 18 => some ⟨16,.object 17,[]⟩
  | _ => none

def wrapped (i : ObjectId) := callable i || (binding i).isSome
def target (i : ObjectId) := (binding i).map (·.target)

def shallow : HasInstance.Ops Unit :=
  {ordinary wrapped with target := fun _ i => target i}

def layers : Nat → HasInstance.Ops Unit
  | 0 => shallow
  | n+1 => {shallow with delegate :=
      fun h f v => (hooks method (layers n)).run h v (.object f)}

def wrappers : Store := (((created.allocate fn).2.allocate fn).2.allocate fn).2

theorem binding_step {i b} (captured : binding i = some b) (fuel : Nat) (h : Store) (x : V) :
    HasInstance.run (layers (fuel+1)) h (.object i) x =
    (hooks method (layers fuel)).run h x (.object b.target) := by
  have runs : (layers (fuel+1)).callable h i = true := by
    change (callable i || (binding i).isSome) = true
    rw [captured]
    exact Bool.or_true _
  have targets : (layers (fuel+1)).target h i = some b.target := by
    change target i = _
    rw [target,captured]; rfl
  exact HasInstance.bound_first runs targets

end JsProof.Test262.FunctionMembership
