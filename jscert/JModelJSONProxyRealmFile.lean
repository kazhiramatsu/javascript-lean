import JModelJSONProxyFile
import Test262JSONStringProxyRealm

/-!
Distinguish the foreign revoked proxy from the active local stringify
entry. Check constructor identity on the freshly allocated local error.
The setup TypeError returns the same state it received.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONProxyRealmFile
open Test262 Objects JSONStringProxyRealm
open AsyncMachine (Ends)
open JSONStringValue (evaluate)

def Read (h : JSONStringRealm.State) (i : ObjectId) (name : String) (depth : Nat) (v : ObjectId) :=
  ∀ hooks, Ends (JSONEffect.lift (fun s => Objects.get hooks s i (GeneratorMeta.key name)
    (.object i) depth)) h (.normal (.object v)) h

theorem property {h i name v} : Read h i name 1 v ↔ Reads h i name v :=
  forall_congr' fun _ => ImmutableMachine.action.trans get_iff.symm

theorem constructor_read {s i r} :
    Read s i "constructor" 2 (loc r .typeError) ↔ Constructor s i r :=
  forall_congr' fun _ => ImmutableMachine.action.trans get_iff.symm

structure Run (p : JSONStringProxyRealm.Program) (s : JSONStringProxy.World)
    (h : JSONStringRealm.State) (err : ObjectId) (u : JSONStringRealm.State) : Prop where
  frame : Read host 16 "global" 1 (loc true .global)
  factory : Read host (loc true .global) "Proxy" 1 (loc true .proxy)
  maker : Read host (loc true .proxy) "revocable" 1 (loc true .revocable)
  setup : JSONProxyFile.declaration JSONStringProxyRealm.start p.handle p.target .blank (.revoked true) s
  active : Entry s.heap false
  requested : Read s.heap (loc p.remoteExpectation .global) "TypeError" 1
    (loc p.remoteExpectation .typeError)
  failure : ∃ v t proxy slot,
    Ends (JSONCommands.operand evaluate p.input) s.heap v t ∧
    Ends (JSONCommands.operand evaluate (.variableRef p.handle)) t (.object proxy) h ∧
    JSONStringProxy.findProxy s.slots proxy = some slot ∧ slot.foreign = true ∧
    slot.link = .revoked ∧ JSONEffect.Emit
      (JSONSetupPlan.run (JSONStringProxy.ops s.slots h) 64 0 v (.object proxy) .undef)
      h (.typeError,h)
  localError : Built h false err u
  observed : Read u err "constructor" 2 (loc p.remoteExpectation .typeError)

theorem run {p s h err u} : Run p s h err u ↔ Observation p s h err u := by
  constructor
  · intro r
    obtain ⟨v,t,i,slot,a,b,c,d,e,f⟩ := r.failure
    exact ⟨⟨property.mp r.frame,property.mp r.factory,property.mp r.maker⟩,
      JSONProxyFile.declared.mp r.setup,r.active,property.mp r.requested,
      ⟨v,t,i,slot,ImmutableMachine.action.mp a,ImmutableMachine.action.mp b,c,d,e,
        JSONSetupPlan.run_iff.mp f⟩,r.localError,constructor_read.mp r.observed⟩
  · intro r
    obtain ⟨v,t,i,slot,a,b,c,d,e,f⟩ := r.failure
    exact ⟨property.mpr r.factory.1,property.mpr r.factory.2.1,property.mpr r.factory.2.2,
      JSONProxyFile.declared.mpr r.setup,r.activeEntry,property.mpr r.requested,
      ⟨v,t,i,slot,ImmutableMachine.action.mpr a,ImmutableMachine.action.mpr b,c,d,e,
        JSONSetupPlan.run_iff.mpr f⟩,r.localError,constructor_read.mpr r.observed⟩

def Evidence (p : JSONStringProxyRealm.Program) := ∃ s h err u, Run p s h err u

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => run

theorem local_error {p} (ok : Evidence p) : p.remoteExpectation = false :=
  local_identity (evidence_iff.mp ok)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringProxyRealm.Pass strict src ↔ Accepted sys s JSONStringProxyRealm.lexAll JSONStringProxyRealm.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONProxyRealmFile
