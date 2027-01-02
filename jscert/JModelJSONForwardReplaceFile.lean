import JModelJSONSourceRun
import Test262JSONForwardReplace

/-!
Each branch of a replacement block uses the captured bindings and
its own key queue. Previously allocated entries must still occupy the
same addresses with equal objects after the complete reviver trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONForwardReplaceFile
open Test262 JSONForwardReplace
open JSONForwardInputs (Capture setup Ready)
open JSONForwardEffects (world Observed)
open AsyncMachine (Ends)
open IsolatedRead (demand)

def Run (base : Capture) (arg : JSONForwardEffects.Input) (q : Block) :=
  ∃ expected root h f v s,
    Ends (demand (keys base arg q)) () expected () ∧
    JSONSourceRun.Run base.heap q.source root h f (world arg q.handler h)
      {pending := expected} (.normal v,s) ∧
    Observed arg q.handler h ∧
    (∀ i o, base.heap.node i = some o → s.node i = some o) ∧
    ∀ c ∈ q.claims, JSONForwardClaims.Saw s arg v c

theorem run {base arg q} : Run base arg q ↔ Ran base arg q := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr ?_ JSONSourceRun.run
  rw [IsolatedRead.trace,IsolatedRead.asked]

theorem preserve {base arg q} (ok : Run base arg q) :
    ∃ expected root h f v s,
      JSONSourceRun.Run base.heap q.source root h f (world arg q.handler h)
        {pending := expected} (.normal v,s) ∧
      ∀ i o, base.heap.node i = some o → s.node i = some o := by
  obtain ⟨expected,root,h,f,v,s,_,walk,_,frame,_⟩ := ok
  exact ⟨expected,root,h,f,v,s,walk,frame⟩

def Evidence (p : JSONForwardReplace.Program) :=
  let base := setup p.replacements
  Ready base ∧ ∀ q ∈ p.blocks, ∀ x ∈ arguments base q, Run base x q

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  and_congr .rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => run)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONForwardReplace.Pass strict src ↔ Accepted sys s JSONForwardReplace.lexAll JSONForwardReplace.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONForwardReplaceFile
