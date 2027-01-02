import FlowClassStringProtocolRun
import FlowClassRegExpFlagsAccess
import FlowClassStringFlagGetter

/-! Install a callable symbol table alongside ordinary flag accessors.
    IsRegExp observes the value of @@match before consulting the internal slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open StringScripts (State World matchKey)
open StringScripts.StringFlow (V OutcomeCode)
open Flow.Linear (machine)
open Flow.Effect (Implements)

def lookup (sc : Scope) := Flow.FlagSchedule.access (handler sc) accessor 3

theorem lookup_iff (sc i k) :
    Implements machine (lookup sc i k) (fun h => read sc h i k) :=
  Flow.FlagSchedule.access_iff (handles sc) accessor 3 i k

def probe (sc : Scope) : V → OutcomeCode Bool
  | .object i =>
    Flow.ObjectEffect.next (lookup sc i matchKey) fun v =>
      .done (.normal (if v = Objects.Value.undef then (original sc i).isSome else Objects.Properties.truthy v))
  | _ => .done (.normal false)

theorem probe_iff (sc v) :
    Implements machine (probe sc v) (fun h => isRegExp sc h v) := by
  cases v with
  | object i =>
    exact Flow.ObjectEffect.chain (lookup_iff sc i matchKey)
      (k := fun v => .done (.normal (if v = Objects.Value.undef then (original sc i).isSome
        else Objects.Properties.truthy v)))
      (g := fun v h => some (.normal (if v = Objects.Value.undef then (original sc i).isSome
        else Objects.Properties.truthy v),h)) (fun _ => Implements.done _)
  | _ => exact Implements.done _

def table (sc : Scope) (call : V → V → List V → OutcomeCode V) : Flow.StringProtocol.Methods State :=
  ⟨⟨⟨lookup sc, callable, call⟩,probe sc⟩,fun _ _ => .blocked "no primitive hook"⟩

theorem table_models {sc call} {invoke : World → V → V → List V → Option (Outcome State V)}
    (ok : ∀ fn recv args, Implements machine (call fn recv args)
      fun h => invoke h fn recv args) :
    Flow.StringProtocol.Models (table sc call) {ops sc with strings.conversion.call := invoke} :=
  ⟨⟨⟨lookup_iff sc,fun _ _ => rfl,ok⟩,probe_iff sc⟩,fun _ _ => Implements.blocked _⟩

end JsProof.Test262.StringFlags.FlagFlow
