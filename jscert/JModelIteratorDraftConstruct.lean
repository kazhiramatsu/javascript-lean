import JModelIteratorDraftMetadata

/-!
The isConstructor helper uses the method itself as newTarget. The subsequent new expression allocates its own empty array and cursor, finds join through inheritance and concludes with a language TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProposal
open Test262 Objects AsyncMachine
open GeneratorMeta (V Store key Probe)
open IteratorDraft (Method graph realm Attempt cursor created)
open Flow.Linear (Code effect fetch insist trace_iff)

open IteratorDraft (base arrayProto valuesId arrayIterProto)
open Constructors (reflectConstructGate)

def requireMethod (calls : Calls Unit) (i : ObjectId) (name : String)
    (fuel target : Nat) : Code Store Unit :=
  .read fun h =>
    fetch (Objects.get calls h i (key name) (.object i) fuel) fun
      | (.normal (.object j),t) => insist (decide (j = target)) (.write t (.done ()))
      | _ => .blocked "method object"

theorem lookup {calls : Calls Unit} {i j : ObjectId} {name : String}
    {fuel : Nat} {h t : Store} (found : Get calls h i (key name) (.object i) fuel
      (.normal (.object j),t)) : Ends (requireMethod calls i name fuel j) h () t := by
  rw [relation,Flow.Linear.runs_iff,requireMethod,effect,get_iff.mp found]
  dsimp only [fetch]
  rw [decide_eq_true rfl]
  rfl

def helper : Code Store Unit :=
  match reflectConstructGate .ordinary (.method Method.join.entry) with
  | .invalidNewTarget => insist (Harness.accepts none (.flag (!false)) .undef) (.done ())
  | .proceed => insist (Harness.accepts none (.flag (!true)) .undef) (.done ())
  | .invalidTarget => .blocked "invalid ordinary target"

def construct (calls : Calls Unit) : Code Store (Objects.Completion Unit) :=
  (requireMethod calls base "join" 1 Method.join.id).bind fun _ =>
    helper.bind fun _ =>
      fetch (Arrays.literal (some arrayProto) []) fun a =>
        (Flow.Plan.action (fun h => some (h.allocate a)) "array").bind fun i =>
          (requireMethod calls i "values" 2 valuesId).bind fun _ =>
            (Flow.Plan.action (fun h => some (h.allocate {prototype := some arrayIterProto}))
                "iterator").bind fun j =>
              (requireMethod calls j "join" 3 Method.join.id).bind fun _ =>
                .done (IteratorDraft.evaluateNew (.method Method.join.entry))

theorem construct_run (calls : Calls Unit) (h : IteratorDraft.Attempt) :
    Ends (construct calls) realm .typeError cursor.2 := by
  rw [construct,AsyncMachine.bind]
  refine ⟨(),realm,lookup (h.method.2.2.1 calls),AsyncMachine.bind.mpr ⟨(),realm,?_,?_⟩⟩
  · rw [helper]
    have yes := (Harness.accepts_iff ..).mpr h.assertFalse
    exact checked.mpr ⟨yes,relation.mpr .done⟩
  · rw [h.arrayCreated,fetch,AsyncMachine.bind]
    refine ⟨created.1,created.2,action_iff.mpr rfl,AsyncMachine.bind.mpr
      ⟨(),created.2,lookup (h.values calls),AsyncMachine.bind.mpr
        ⟨cursor.1,cursor.2,action_iff.mpr rfl,AsyncMachine.bind.mpr
          ⟨(),cursor.2,lookup (h.inherits calls),?_⟩⟩⟩⟩
    rw [h.denied]
    exact relation.mpr .done

theorem construct_iff {calls : Calls Unit} {t : Store} {r : Objects.Completion Unit} :
    Ends (construct calls) realm r t ↔ IteratorDraft.Attempt ∧ r = .typeError ∧ t = cursor.2 := by
  constructor
  · intro ok
    exact ⟨IteratorDraft.rejected,unique ok (construct_run calls IteratorDraft.rejected)⟩
  · rintro ⟨h,rfl,rfl⟩
    exact construct_run calls h

end JsProof.JSCert.Registered.IteratorProposal
