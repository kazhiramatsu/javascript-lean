import Test262IteratorProposalValidation
import ObjectStringRequire

/-! Function.prototype.call forwards the actual receiver unchanged.
Reuse the existing receiver/argument projection without introducing
RequireObjectCoercible or boxing into iterator proposal methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalCall
open Objects
open IteratorProposal (Method)
open IteratorPlan (iterCtor iterProto staticRead static_get)
open IteratorCrossBrand (callId)
open IteratorSurface (globalId)
open IteratorProposalValidation (request)
open GeneratorMeta (key V)
open Iteration.Proposal (start Started start_iff)
open Iteration.Guard (Prepared Context)
open Strings.Require (receiver supplied)

variable {S : Type}

def bound (h : Heap S) (m : Method) :=
  decide (staticRead h globalId (key "Iterator") = some (.object iterCtor) ∧
    staticRead h iterCtor (key "prototype") = some (.object iterProto) ∧
    staticRead h iterProto (key m.name) = some (.object m.id) ∧
    staticRead h m.id (key "call") = some (.object callId))

def Bound (h : Heap S) (m : Method) :=
  IteratorProposalSurface.resolve m.id = some (.method m.entry) ∧
  ∀ op : Calls S,
    Get op h globalId (key "Iterator") (.object globalId) h.nodes.length (.normal (.object iterCtor),h) ∧
    Get op h iterCtor (key "prototype") (.object iterCtor) h.nodes.length (.normal (.object iterProto),h) ∧
    Get op h iterProto (key m.name) (.object iterProto) h.nodes.length (.normal (.object m.id),h) ∧
    Get op h m.id (key "call") (.object m.id) h.nodes.length (.normal (.object callId),h)

theorem linked {h : Heap S} {m} (ok : bound h m = true) : Bound h m := by
  unfold bound at ok
  have ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact ⟨(IteratorProposalSurface.resolved m).2.1,
    fun op => ⟨static_get a op,static_get b op,static_get c op,static_get d op⟩⟩

theorem initial (m : Method) : Bound IteratorProposal.initial m := by
  apply linked
  cases m <;> rfl

def beginCall (ops : Context S) (h : Heap S) (m : Method) (args : List V) : Option (Prepared S) := do
  guard (bound h m)
  let actual := supplied args
  start ops h (request m (receiver actual) (receiver (supplied actual))) (receiver args)

theorem forward {ops : Context S} {h m self x y out}
    (ok : beginCall ops h m [self,x,y] = some out) :
    Bound h m ∧ Started ops h (request m x y) self out := by
  unfold beginCall at ok
  obtain ⟨_,found,started⟩ := Assign.bind_some_iff.mp ok
  exact ⟨linked (GeneratorMeta.guarded found),start_iff.mp started⟩

theorem untouched {h : Heap S} {m} (ok : bound h m = true)
    (ops : Context S) (d : Values.Datum) (x y : V) :
    beginCall ops h m [.primitive d,x,y] = some (.typeError,h) := by
  rw [beginCall,ok]
  rfl

end JsProof.Test262.IteratorProposalCall
