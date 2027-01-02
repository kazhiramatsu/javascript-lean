import JModelProxyMutationSteps

/-! On a successful path the returned descriptor or Boolean must be
the callback's own result. Positive claims have a target witness in
the very heap the callback produced. Negative claims need no node. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
variable {B : Type} {target owner fn : ObjectId} {b : Bool}

def Checked (target : ObjectId) (test : Objects.Object → Bool) (t : Heap S) :=
  ∃ o, t.node target = some o ∧ test o = true

theorem checked_iff {test : Objects.Object → A → Bool} {a b : A} :
    Stage (Flow.ProxyEffect.check target test a) h b t ↔
      a = b ∧ h = t ∧ Checked target (fun o => test o a) h := by
  rw [stage,Flow.ProxyEffect.check,Runs.read_iff]
  constructor
  · intro run
    cases eq : h.node target <;> rw [eq] at run
    · cases run
    · rename_i o
      dsimp only at run
      cases yes : test o a <;> rw [yes] at run <;> cases run
      exact ⟨rfl,rfl,o,eq,yes⟩
  · rintro ⟨rfl,rfl,o,hit,yes⟩
    rw [hit]
    dsimp only
    dsimp only at yes
    rw [yes]
    exact .done

theorem validated {test : Objects.Object → Bool} {answer : Bool} :
    Stage (validate target test answer) h b t ↔
      answer = b ∧ h = t ∧ (b = true → Checked target test t) := by
  cases answer with
  | false =>
    rw [stage,validate,Runs.done_iff]
    exact ⟨fun ⟨rfl,rfl⟩ => ⟨rfl,rfl,fun no => by cases no⟩,
      fun ⟨rfl,rfl,_⟩ => ⟨rfl,rfl⟩⟩
  | true =>
    rw [validate,checked_iff]
    exact ⟨fun ⟨rfl,rfl,yes⟩ => ⟨rfl,rfl,fun _ => yes⟩,
      fun ⟨rfl,rfl,yes⟩ => ⟨rfl,rfl,yes rfl⟩⟩

theorem callback {p : Flow.ObjectEffect.Operation S A} {q : A → Code S B} {x : B} :
    Stage (ordinary api target (next (lift p) q)) h x t ↔
      api.links h target = .ordinary ∧ ∃ a u, p h = some (.normal a,u) ∧ Stage (q a) u x t := by
  rw [stage,enter,next,Runs.bind_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨out,u,first,last⟩
    cases out with
    | normal a => exact ⟨a,u,(atomic p).mp first,stage.mpr last⟩
    | _ => cases last
  · rintro ⟨a,u,yes,done⟩
    exact ⟨_,_,(atomic p).mpr yes,stage.mp done⟩

theorem counted {p : Flow.ObjectEffect.Operation S A} {test : Objects.Object → Bool}
    {flag : A → Bool} :
    Stage (ordinary api target (next (lift p) fun x => validate target test (flag x))) h b t ↔
      api.links h target = .ordinary ∧ (∃ a, p h = some (.normal a,t) ∧ flag a = b) ∧
      (b = true → Checked target test t) := by
  rw [callback]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,u,yes,done⟩
    obtain ⟨eq,rfl,proof⟩ := validated.mp done
    exact ⟨⟨a,yes,eq⟩,proof⟩
  · rintro ⟨⟨a,yes,eq⟩,proof⟩
    exact ⟨a,t,yes,validated.mpr ⟨eq,rfl,proof⟩⟩

end JsProof.JSCert.Registered.ProxyCommit
