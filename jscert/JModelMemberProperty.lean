import Test262MemberIdentifier
import FlowClassOrdinaryRead
import FlowObjectAccept

/-!
Follow the ordinary reference compiler from base evaluation to PutValue.
The optional observation is a real property read on the resulting heap.
A verified own data property rules out a getter mutating that heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MemberWrite
open Test262 Test262.MemberIdentifier
open GeneratorMeta (V)
open Values (Text)
open ObjectBox (World)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff lift atomic require require_iff)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
variable {Q R : Type} {sys : System World Q R} {h t : World}
  {fire : Dispatcher ObjectBox.State Q R} {f : MemberIdentifier.Frame}
  {strict : Bool} {id : Objects.ObjectId} {key : Text} {query : Option Query}

def invoke : Dispatcher ObjectBox.State Q R :=
  fun fn self args => lift fun s => some (MemberIdentifier.calls fn self args s)

theorem invoked : Dispatches sys invoke MemberIdentifier.calls :=
  fun _ _ _ => atomic _

def write (fire : Dispatcher ObjectBox.State Q R) (f : MemberIdentifier.Frame) (strict : Bool) :=
  Flow.OrdinaryReference.set CompoundAccess.plain fire strict
    (lift f.base) (lift f.index) (.done (.normal f.rhs))

theorem write_iff (ok : Dispatches sys fire MemberIdentifier.calls)
    {result : Objects.Completion V} :
    Runs sys (write fire f strict) h result t ↔
    Objects.Assignment.Executes (f.actions strict) h (result,t) := by
  rw [write,Flow.OrdinaryReference.set_iff (ops := CompoundAccess.plain)
    ok (atomic f.base) (atomic f.index) (Flow.Effect.Implements.done (Objects.Completion.normal f.rhs))
    strict,Objects.Assignment.run_iff]
  exact Iff.rfl

def read (fire : Dispatcher ObjectBox.State Q R) (id : Objects.ObjectId) (key : Text) :
    Plan World Q R (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get fire id (.string key) (.object id) h.nodes.length

theorem read_iff (ok : Dispatches sys fire MemberIdentifier.calls) {v : V} :
    Runs sys (read fire id key) h (.normal v) t ↔
      Objects.Get MemberIdentifier.calls h id (.string key) (.object id)
        h.nodes.length (.normal v,t) := by
  rw [read,Runs.read_iff,Flow.OrdinaryAccess.get_iff ok]
  exact Objects.get_iff.symm

theorem unchanged {v w : V} {o : Objects.Object} (node : h.node id = some o)
    (own : o.own (.string key) = some (.fresh v))
    (seen : Objects.Get MemberIdentifier.calls h id (.string key) (.object id)
        h.nodes.length (.normal w,t)) : w = v ∧ t = h := by
  have hit : Objects.Get MemberIdentifier.calls h id (.string key) (.object id) 1
      (.normal v,h) := ⟨_,.own node own,.data⟩
  have eq := seen.deterministic hit
  exact ⟨Objects.Completion.normal.inj (congrArg Prod.fst eq),congrArg Prod.snd eq⟩

end JsProof.JSCert.Registered.MemberWrite
