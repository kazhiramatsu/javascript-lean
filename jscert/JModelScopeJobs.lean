import JModelFiles
import FlowClassWithFile
import FlowClassSymbolRealmFile
import FlowClassSymbolRegistryFile
import FlowAsyncIteratorRejectFile
import FlowAsyncIteratorCloseFile
import FlowAsyncIteratorWaitFile
import FlowTemporalNumericFile

/-!
A with statement is admitted only in sloppy mode. Symbol lookups
retain the script's cut and the registry mode. Each iterator profile
starts a separate assertion driver and records its final queue.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem proxy_scope {helper} :
    ProxyWith.Pass helper mode src ↔
      mode = false ∧ Accepted sys s ProxyWith.lexAll ProxyWith.parse mode src
        (fun p => p.commands.any ProxyWith.Command.scope = true ∧
          ∃ t, ProxyWith.ScopeFlow.Traced (ProxyWith.start helper) p.commands t ∧
            t.events.any ProxyWith.Event.observation = true) := by
  rw [accepted_iff, ← ProxyWith.ScopeFlow.pass_iff]
  constructor
  · rintro ⟨ok,ts,p,t,l,r,used,ran,test⟩
    exact ⟨ok,ts,p,l,r,used,t,ran,test⟩
  · rintro ⟨ok,ts,p,l,r,used,t,ran,test⟩
    exact ⟨ok,ts,p,t,l,r,used,ran,test⟩

theorem symbol_realm :
    SymbolRealm.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) SymbolRealm.parse mode src
        (fun p => ∀ call, SymbolRealm.RealmFlow.Executed call p Symbols.world Symbols.world) := by
  rw [← SymbolRealm.RealmFlow.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem symbol_registry :
    SymbolRegistry.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) SymbolRegistry.parse mode src
        SymbolRegistryScript.RegistryFlow.Success := by
  rw [← SymbolRegistryScript.RegistryFlow.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem symbol_registry_realm :
    SymbolRegistryRealm.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) SymbolRegistryRealm.parse mode src
        SymbolRegistryScript.RegistryFlow.Success := by
  rw [← SymbolRegistryScript.RegistryFlow.realm_pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem adapter_reject :
    AsyncIteratorReject.Pass mode src ↔
      Accepted sys s AsyncIteratorReject.lexAll AsyncIteratorReject.parse mode src
        (fun p => ∃ t, AsyncIteratorRejectComposition.Trace p t) := by
  rw [← AsyncIteratorRejectComposition.pass_iff]
  exact execution

theorem adapter_close :
    AsyncIteratorClose.Pass mode src ↔
      Accepted sys s AsyncIteratorClose.lexAll AsyncIteratorClose.parse mode src
        (fun p => ∃ t, AsyncIteratorCloseComposition.Trace p t) := by
  rw [← AsyncIteratorCloseComposition.pass_iff]
  exact execution

theorem adapter_wait :
    AsyncIteratorWait.Pass mode src ↔
      Accepted sys s AsyncIteratorWait.lexAll AsyncIteratorWait.parse mode src
        (fun p => ∃ t, AsyncIteratorWaitComposition.Trace p t) := by
  rw [← AsyncIteratorWaitComposition.pass_iff]
  exact execution

theorem temporal_numeric :
    TemporalNumeric.Pass mode src ↔
      Accepted sys s TemporalNumeric.lexAll TemporalNumeric.parse mode src
        (TemporalNumericComposition.File mode) := by
  rw [accepted_iff, ← TemporalNumericComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
