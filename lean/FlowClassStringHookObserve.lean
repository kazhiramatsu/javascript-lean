import FlowClassStringHookBody

/-! Record the actual return and every observed arguments slot in
    the final heap. Only an abrupt result gets a constructor lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def Raised (h : World) (r : Strings.Protocol.Result State) : Prop :=
  h.node h.nodes.length = none ∧ r.1 = .throwValue (.object h.nodes.length) ∧
    Reads ⟨h.nodes.length,PrimitiveHome.key "constructor",.object 5⟩ r.2

theorem raised_iff {h r} : Raised h r ↔ Threw h r :=
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,reads_iff.mp c⟩,fun ⟨a,b,c⟩ => ⟨a,b,reads_iff.mpr c⟩⟩

def Observations (p : Program) (h : World) (r : Strings.Protocol.Result State) : Prop :=
  match p.body with
  | .record x =>
    r.1 = .normal (some sentinel) ∧ sentinel ≠ target ∧
    Slots h target p.input.actuals r.2 ∧ r.2.extra.count "call" = 1 ∧
    p.input.actuals.length = x.length ∧ p.input.actuals = x.values.map Objects.Value.primitive ∧
    ∀ n, x.count = some n → r.2.extra.count "call" = n
  | _ => Raised h r

theorem observes_iff {p h r} : Observations p h r ↔ Observed p h r := by
  unfold Observations Observed
  cases p.body with
  | record x =>
    exact ⟨fun ⟨a,b,slots,c⟩ => ⟨a,b,slots_iff.mp slots,c⟩,
      fun ⟨a,b,slots,c⟩ => ⟨a,b,slots_iff.mpr slots,c⟩⟩
  | _ => exact raised_iff

theorem lookup_iff {p : Program} {h} :
    Runs machine (get 23 (property p.method)) h (lookupResult h p.body).1
      (lookupResult h p.body).2 ↔
    Get getter h 23 (property p.method) target 3 (lookupResult h p.body) :=
  (Flow.OrdinaryAccess.get_iff fires 23 (property p.method) target 3).trans get_iff.symm

end JsProof.Test262.StringHook.HookFlow
