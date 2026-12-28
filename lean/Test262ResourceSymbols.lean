import Test262ResourceSymbolsRead

/-! Relate host calls, ordinary reads, the frozen descriptor probes, and the registry to the declaration the Script actually compares. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceSymbols
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

theorem realm_pair (k : Family) : ∃ h, bound = some h ∧
    Reads .sync h 2 "Symbol" (.object 19) ∧ Reads .sync h 2 "OSymbol" (.object 26) ∧
    Reads .sync h 19 (ResourceStack.disposeSymbol k) (.symbol (marker k)) ∧
    Reads .sync h 26 (ResourceStack.disposeSymbol k) (.symbol (marker k)) := by
  refine ⟨bound.getD realm,rfl,load_iff.mp rfl,load_iff.mp rfl,load_iff.mp ?_,load_iff.mp ?_⟩
  · cases k <;> rfl
  · cases k <;> rfl

theorem shared_iff (k j : Family) : execute (.shared k j) = some () ↔ k = j := by
  cases k <;> cases j <;> decide

theorem locked (j : Family) :
    Constants.FrozenProbe (ResourceStack.calls .sync) realm 19
      (key (ResourceStack.disposeSymbol j)) (.symbol (marker j)) (str "unlikelyValue") := by
  have installed : realm.node 19 = some ((realm.node 19).getD {}) := by rfl
  apply Constants.frozen_probe _ installed
  · cases j <;> rfl
  · intro h; cases h

def Effect : Program → Prop
  | .registry k =>
    Reads .sync realm 19 "keyFor" (.object 23) ∧
    Reads .sync realm 19 (ResourceStack.disposeSymbol k) (.symbol (marker k)) ∧
    ∀ p, registryKey p (marker k) = none
  | .shared k j =>
    k = j ∧ ∃ h, bound = some h ∧ Reads .sync h 2 "Symbol" (.object 19) ∧
      Reads .sync h 2 "OSymbol" (.object 26) ∧
      Reads .sync h 19 (ResourceStack.disposeSymbol k) (.symbol (marker k)) ∧
      Reads .sync h 26 (ResourceStack.disposeSymbol j) (.symbol (marker k))
  | .descriptor k j fields =>
    frozen fields = true ∧
      Reads .sync realm 19 (ResourceStack.disposeSymbol k) (.symbol (marker k)) ∧
      Constants.FrozenProbe (ResourceStack.calls .sync) realm 19
        (key (ResourceStack.disposeSymbol j)) (.symbol (marker j)) (str "unlikelyValue")

theorem effect {p} (ok : execute p = some ()) : Effect p := by
  cases p with
  | registry k => exact ⟨load_iff.mp rfl,local_member k,registry_miss k⟩
  | shared k j =>
    cases (shared_iff k j).mp ok
    exact ⟨rfl,realm_pair k⟩
  | descriptor k j f =>
    refine ⟨?_,local_member k,locked j⟩
    have last : (guard (frozen f) : Option Unit) = some () := by
      cases k <;> cases j <;> exact ok
    exact gate.mp last

def verify (host helper : Bool) (p : Program) :=
  decide (host = p.foreign ∧ helper = p.helper) && (execute p).isSome

def Verified (host helper : Bool) (p : Program) :=
  host = p.foreign ∧ helper = p.helper ∧ execute p = some () ∧ Effect p

theorem verified {host helper p} : verify host helper p = true ↔ Verified host helper p := by
  constructor
  · intro ok
    obtain ⟨attrs,accept⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨h,a⟩ := of_decide_eq_true attrs
    cases done : execute p with
    | none => rw [done] at accept; cases accept
    | some u => cases u; exact ⟨h,a,done,effect done⟩
  · rintro ⟨rfl,rfl,run,_⟩
    rw [verify,run,decide_eq_true (And.intro rfl rfl)]
    rfl

def Accepted (host helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified host helper p

theorem proved {src header body : String} {ts : Tokens} {p : Program} {host helper}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : verify host helper p = true) (strict : Bool) : Accepted host helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,syntaxOk,verified.mp ok⟩

def check := verify false false
def Pass := Accepted false false

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  proved (host := false) (helper := false) bind comment tokens syntaxOk ok strict

end JsProof.Test262.ResourceSymbols
