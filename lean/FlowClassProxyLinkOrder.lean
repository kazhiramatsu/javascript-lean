import FlowClassProxyLinkLayer
import FlowClassLinearGuard

/-! Order-sensitive composition for setPrototypeOf. A false result
    needs no evidence for the target. On a non-extensible target the
    final comparison uses the state left by both nested queries. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

variable {s t u r : World} {i : ObjectId} {p : Option ObjectId} {l : Link} {cb : Callback}
    {args first second : Log} {answer actual : V}

theorem stops
    (seen : Flow.Runs machine (choose i (.set p)) s (.invoke l cb) s)
    (trapped : Finished (callback i l (.set p) cb) s (.normal answer) args t)
    (no : Properties.truthy answer = false) :
    Finished (method i (.set p)) s (.normal (flag false)) (args ++ []) t := by
  have selected := (Flow.Linear.returning (chosen i (.set p) s)).mp seen
  exact (method_effect i (.set p) s).trace.mpr
    (set_stops selected.1 ((called_effect ..).trace.mp trapped) no)

theorem checked_parent
    (seen : Flow.Runs machine (choose i (.set p)) s (.invoke l cb) s)
    (trapped : Finished (callback i l (.set p) cb) s (.normal answer) args t)
    (yes : Properties.truthy answer = true)
    (status : Finished (drive s.links.length l.target .extensible)
      t (.normal (flag false)) first u)
    (checked : Finished (drive s.links.length l.target .get) u (.normal actual) second r) :
    Finished (method i (.set p)) s
      (if actual = fromProto p then .normal (flag true) else .abrupt (.inconsistent .set))
      (args ++ (first ++ (second ++ []))) r := by
  have sel := (Flow.Linear.returning (chosen i (.set p) s)).mp seen
  have cbHit := (called_effect i l (.set p) cb s).trace.mp trapped
  have statusHit := (driven s.links.length l.target .extensible t).trace.mp status
  have readHit := (driven s.links.length l.target .get u).trace.mp checked
  apply (method_effect i (.set p) s).trace.mpr
  by_cases eq : actual = fromProto p
  · rw [ite_eq_left eq]
    rw [eq] at readHit
    exact set_order sel.1 cbHit yes statusHit readHit
  rw [ite_eq_right eq]
  exact set_mismatch sel.1 cbHit yes statusHit readHit eq

end JsProof.Test262.ProxyPrototype.LinkFlow
