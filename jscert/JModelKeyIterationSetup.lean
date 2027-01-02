import Test262KeyIteration
import FlowForInWalk
import FlowClassLinearGuard
import JModelAsyncMachine

/-!
Prepare the receiver and resolve its name before the optional copy.
A for-in copy allocates its own destination, suppresses duplicate keys
and pushes only the source's own keys before the API snapshots them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyVisit
open Test262 Test262.KeyIteration
open Objects (ObjectId Heap)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
open Values (Text)
variable {h t u : KeyIteration.World} {xs ys : List KeyIteration.Setup} {i j : ObjectId}
  {temp : Option ObjectId} {api : KeyIteration.API} {out : Objects.Enumerate.Trace KeyIteration.Context}
  {p : KeyIteration.Program} {strict : Bool} {src : String}

def step (x : KeyIteration.Setup) : Code KeyIteration.World Unit :=
  AsyncMachine.modify fun h => configure h x

def Configured (h : KeyIteration.World) (xs : List KeyIteration.Setup) (t : KeyIteration.World) :=
  Ends (Flow.Series.compile step xs) h () t

theorem configured : Configured h xs t ↔ Prepared h xs t := by
  rw [Configured,AsyncMachine.relation]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun run => by cases run; rfl⟩
  | cons op tail ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .step (AsyncMachine.modify_iff.mp (AsyncMachine.relation.mpr first)) (ih.mp rest)
    · intro ok
      cases ok with
      | step head rest =>
        exact ⟨_,AsyncMachine.relation.mp (AsyncMachine.modify_iff.mpr head),ih.mpr rest⟩

theorem append :
    Configured h (xs ++ ys) t ↔ ∃ u, Configured h xs u ∧ Configured u ys t :=
  Flow.Series.trace_append

def resolveBase (name : String) (api : KeyIteration.API) : Code KeyIteration.World ObjectId :=
  .read fun h => fetch (resolve h name) fun i => insist (allowed h i api) (.done i)

theorem resolved {name : String} :
    Ends (resolveBase name api) h i h ↔ resolve h name = some i ∧ allowed h i api = true := by
  rw [AsyncMachine.relation,resolveBase,Flow.Runs.read_iff,fetching]
  constructor
  · rintro ⟨_,found,run⟩
    obtain ⟨valid,done⟩ := insisting.mp run
    cases (Flow.Runs.done_iff.mp done).1
    exact ⟨found,valid⟩
  · rintro ⟨found,valid⟩; exact ⟨_,found,insisting.mpr ⟨valid,.done⟩⟩

def allocate : Code KeyIteration.World ObjectId :=
  .action (fun h => create h (.array [])) "Could not allocate the key buffer."

def Copied (h : KeyIteration.World) (i : ObjectId) (copy : Bool) (dest : Option ObjectId)
    (t : KeyIteration.World) :=
  if copy then
    ∃ j u ks, dest = some j ∧ Ends allocate h j u ∧
      Flow.ForInLoop.Completed (Flow.ForInLoop.compile (copyOwn i j)) u
        (Objects.ForIn.start i) ks t
  else dest = none ∧ t = h

theorem copied {copy : Bool} :
    Copied h i copy temp t ↔ Prefix h i copy temp t := by
  rw [Copied,Prefix]; split
  · exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr AsyncMachine.action_iff
        (Flow.ForInLoop.completed_iff (Flow.ForInLoop.models _)))
  · exact Iff.rfl

end JsProof.JSCert.Registered.KeyVisit
