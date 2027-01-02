import JModelJSONWriter
import JModelJSONSelect

/-!
Compose replacer selection, width conversion, wrapper creation and
recursive serialization. A failed setup blocks the writer. Even an
omitted value must have been produced by a completed traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSetupPlan
open Objects
open Values (Text)
open JSONSetup (Ops)
open AsyncMachine (Ends)
open Flow.Linear (effect)
variable {S : Type} {ops : Ops S} {n proto : Nat} {s t : Heap S} {v replacer space : Objects.Value}
  {cfg : JSONWrite.Settings} {out : Outcome S (Option Text)}

def run (ops : Ops S) (n proto : Nat) (v replacer space : Objects.Value) :
    JSONEffect.Op S (Option Text) :=
  JSONEffect.proceed (JSONSelect.configure ops replacer space)
    (fun cfg => JSONWriter.start ops.writer n cfg proto v)

theorem executed : effect (run ops n proto v replacer space) s =
    JSONSetup.run ops n proto s v replacer space := by
  rw [run,JSONEffect.followed,JSONSelect.settings,JSONSetup.run]
  exact JSONEffect.chain rfl fun _ _ => JSONWriter.start_eq _ _ _ _ _ _

theorem run_iff :
    JSONEffect.Emit (run ops n proto v replacer space) s out ↔
    JSONSetup.Run ops n proto s v replacer space out := by
  rw [JSONEffect.emitted,executed,JSONSetup.run_iff]

theorem gap (ok : Ends (JSONSelect.configure ops replacer space) s (.normal cfg) t) :
    cfg.gap.length ≤ 10 :=
  JSONSetup.configured_width ((JSONSelect.configured ops (out := (.normal cfg,t))).mp ok)

theorem distinct {names} (ok : Ends (JSONSelect.configure ops replacer space) s (.normal cfg) t)
    (list : cfg.filter = .list names) : names.Nodup :=
  JSONSetup.configured_keys ((JSONSelect.configured ops (out := (.normal cfg,t))).mp ok) list

theorem continue_write (ok : Ends (JSONSelect.configure ops replacer space) s (.normal cfg) t) :
    JSONEffect.Emit (run ops n proto v replacer space) s out ↔
      JSONEffect.Emit (JSONWriter.start ops.writer n cfg proto v) t out :=
  JSONEffect.normal ok

theorem stop {err} (bad : Ends (JSONSelect.configure ops replacer space) s (.throwValue err) t) :
    Ends (run ops n proto v replacer space) s (.throwValue err) t :=
  JSONEffect.raises bad

end JsProof.JSCert.Registered.JSONSetupPlan
