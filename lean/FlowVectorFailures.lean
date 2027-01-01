import FlowVectorBlocks

/-! The nested failure, primitive list, and throwing length probes
have different target and heap obligations. Each probe uses the same
machine as a normal application. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyVectorComposition
open Objects.FunctionDispatch (Invoke)
open FunctionApplyVectors
open Objects.FunctionSurface (V)
open Flow.Observation (exit)
open Objects.FunctionDispatch.Effects (applyWith)
open FunctionCallVectors (forEach same)

def Applies (ops : Objects.ArraySearch.Ops FunctionApplyVectors.State) (budget : Nat)
    (invoke : Invoke FunctionApplyVectors.State) (h : World) (arg array : V)
    (out : Objects.Completion V) (t : World) : Prop :=
  Flow.VM.Trace (Flow.Forward.Profile.expand invoke)
    (Flow.VM.start
      (Flow.Forward.applyWith (Flow.Forward.Profile.arrayLike callable ops budget)
        .function targetId arg array) h)
    (Flow.VM.start (.done (exit id out)) t)

theorem applies_iff {ops budget invoke h arg array out t} :
    Applies ops budget invoke h arg array out t ↔
    applyWith .function callable ops budget invoke h targetId arg array = some (out,t) :=
  Flow.Forward.Profile.apply_iff

def Outer (e : Errors) (v : V) : Prop :=
  let h := supplied [e.a,e.b,e.c]
  nonFunction v = true ∧ Applies basic 32 nested h v argsId .typeError h

def Primitive (v : V) : Prop :=
  nonList v = true ∧ ∀ h, Applies basic 32 done h selfId v .typeError h

def Failures (e : Errors) : Prop :=
  e.badTargets.length ≤ Objects.Arrays.maxLength ∧
  (∀ x ∈ e.badTargets, Outer e x) ∧
  e.badLists.length ≤ Objects.Arrays.maxLength ∧
  (∀ x ∈ e.badLists, Primitive x) ∧
  Applies (searchWith (throwing e.raises)) 32 done aborting selfId argsId
    (.throwValue e.raises) aborting ∧
  aborting.extra.calls = 0 ∧ same e.raises e.caught = true

theorem outer_iff (e : Errors) (v : V) : Outer e v ↔ nonFunction v = true :=
  ⟨fun h => h.1,fun ok => ⟨ok,applies_iff.mpr (blocked ok (triple ..))⟩⟩

theorem primitive_iff (v : V) : Primitive v ↔ nonList v = true :=
  ⟨fun h => h.1,fun bad => ⟨bad,fun h => applies_iff.mpr (failed_list bad h)⟩⟩

theorem failures_iff {e : Errors} : Failures e ↔ rejects e = true := by
  rw [rejects,forEach,forEach,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← ForwardComposition.all_iff (outer_iff e),← ForwardComposition.all_iff primitive_iff]
  constructor
  · rintro ⟨a,b,c,d,_,_,same⟩; exact ⟨⟨⟨a,b⟩,c,d⟩,same⟩
  · rintro ⟨⟨⟨a,b⟩,c,d⟩,same⟩
    exact ⟨a,b,c,d,applies_iff.mpr (abort _),rfl,same⟩

def Coerced (q : Hooks) (t : World) : Prop :=
  Applies (convertedOps q) 32 done (FunctionApplyVectors.start q) selfId argsId (.normal .undef) t ∧
    same t.extra.answer q.expected = true

theorem coerced_iff {q : Hooks} : (∃ t, Coerced q t) ↔ accepts q = true := by
  constructor
  · rintro ⟨t,ran,ok⟩
    have eq : batch q = some (.normal .undef,t) := applies_iff.mp ran
    rw [accepts,eq]
    exact ok
  · intro ok
    unfold accepts at ok
    cases hit : batch q with
    | none => rw [hit] at ok; cases ok
    | some pair =>
      obtain ⟨r,t⟩ := pair
      rw [hit] at ok
      cases r with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | undef => exact ⟨t,applies_iff.mpr hit,ok⟩
          | _ => cases ok
        | _ => cases ok
      | _ => cases ok

end JsProof.Test262.ApplyVectorComposition
