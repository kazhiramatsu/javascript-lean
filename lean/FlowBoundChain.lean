import FlowBoundMethods
import ObjectBoundChain

/-! Route construction through every bound wrapper. Each internal
[[Construct]] call has its own request. The newTarget can be one of
the inner wrappers, the outer wrapper, or unrelated to the chain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BoundMethods
open Objects.BoundForward (Build)
open Objects.BoundForward.Chain (binding prepend)

abbrev BuildPlan (S : Type) := ObjectEffect.Code S (Nat × New) (Objects.Completion Nat) Nat

variable {S : Type}

def create (base : Nat) (depth : Nat) (args : List Objects.Value) (nt : Nat) : BuildPlan S :=
  .send (depth,⟨base+depth,args,nt⟩)

def forward (base : Nat) (links : Objects.BoundForward.Chain.Links) (build : Build S) : Nat × New → BuildPlan S
  | (0,q) => ObjectEffect.lift fun h => build h q.target q.args q.newTarget
  | (d+1,q) => .send (d,send (binding base links d) q.target q.args q.newTarget)

variable {base d k nt : Nat} {links : Objects.BoundForward.Chain.Links} {build : Build S}
  {h t : Objects.Heap S} {args : List Objects.Value} {out : Objects.Completion Nat}

theorem routed_iff :
    Runs (plain (forward base links build)) (create base d args nt) h out t ↔
      Objects.BoundForward.Chain.invoke base links build d h args nt = some (out,t) := by
  induction d generalizing args nt with
  | zero =>
    rw [create,Runs.send_iff,and_iff_right (show (plain _).permit _ _ from trivial)]
    exact Runs.action_iff
  | succ d ih =>
    rw [create,Runs.send_iff,and_iff_right (show (plain _).permit _ _ from trivial),
      Objects.BoundForward.Chain.invoke,Objects.BoundForward.Binding.construct]
    have yes := Objects.ClassDefinition.constructor_iff.mpr
      (Objects.ClassDefinition.Constructible.bound (Objects.BoundForward.Chain.constructor d))
    rw [ite_eq_left yes]
    exact ih

theorem routed_trace :
    VM.Trace (forward base links build) (VM.start (create base d args nt) h)
        (VM.start (.done out) t) ↔
      Objects.BoundForward.Chain.invoke base links build d h args nt = some (out,t) :=
  VM.execution_iff.trans routed_iff

theorem inner_target (le : k ≤ d) :
    Runs (plain (forward base links build)) (create base d args (base+k)) h out t ↔
      build h base (prepend links d args) base = some (out,t) := by
  rw [routed_iff,Objects.BoundForward.Chain.relative _ _ _ _ _ le]

theorem outside_target (other : nt < base ∨ base + d < nt) :
    Runs (plain (forward base links build)) (create base d args nt) h out t ↔
      build h base (prepend links d args) nt = some (out,t) := by
  rw [routed_iff,Objects.BoundForward.Chain.outside _ _ _ _ _ other]

end JsProof.Flow.BoundMethods
