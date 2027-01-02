import JModelAssignForward

/-! A failed [[Set]] bypasses the target invariant test and reports
false. The calling operation decides whether to turn that into a
TypeError. A successful trap validates the post-trap target first. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransfer
open Objects (ObjectId Key Descriptor Heap Object Outcome)
open Objects.Proxies (Link Method Report Hooks)
open Flow (Runs)
open Flow.Linear (effect machine runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.ProxyEffect (dispatch dispatch_iff)
variable {S A B : Type} {ops : Hooks S} {call : Objects.Calls S}
variable {m : Port S}
open Objects.Proxies (checked honorsKeys honorsOwn honorsWrite)

def validate (t : ObjectId) (k : Key) (v : V) (ok : Bool) : Code S Bool :=
  if ok then Flow.ProxyEffect.check t (fun o _ => honorsWrite v (o.own k)) true
  else .done (.normal false)

theorem validate_iff (t k v ok) :
    Implements machine (validate t k v ok) (fun h : Heap S => if ok then do
      let o ← h.node t
      checked (honorsWrite v (o.own k)) h true
      else some (.normal false,h)) := by
  cases ok with
  | false => exact Implements.done _
  | true => exact Flow.ProxyEffect.check_iff t (fun o _ => honorsWrite v (o.own k)) true

def write (ops : Hooks S) (m : Port S) (i : ObjectId) (k : Key) (v r : V) : Code S Bool :=
  dispatch ops.link i (fun id => m.lookup id .write) (ordinary ops m k v r)
    fun f id t => next (m.write f id t k v r) (validate t k v)

theorem write_iff (ok : Models m ops call) (i k v r) :
    Implements machine (write ops m i k v r)
      (fun h => Objects.Proxies.set ops call h i k v r) :=
  dispatch_iff ops .write i
    (direct := ordinary ops m k v r) (ordinary := Objects.Proxies.toOrdinary ops call k v r)
    (trapped := fun h f id t =>
      Objects.Proxies.finishWrite t k v (ops.write h f id t k v r))
    (fun id => ok.lookup id .write) (ordinary_iff ok k v r)
    (fun f id t => chain (ok.write f id t k v r) (validate_iff t k v))

def handler (ops : Hooks S) (m : Port S) (box : Objects.Assign.Boxing S) :
    Flow.PropertyTransfer.Handler S
  | _,.box v => .action (fun h => box h v) "no wrapper"
  | _,.keys i => keys ops m i
  | _,.own i k => own ops m i k
  | _,.read i k => read ops m i k (.object i)
  | _,.write i k v => write ops m i k v (.object i)

theorem handles (ok : Models m ops call) (box) :
    Flow.PropertyTransfer.Handles (Objects.Proxies.methods ops call box) (handler ops m box) := by
  intro B req h
  cases req with
  | box => exact Flow.Linear.action _ _ h
  | keys i => exact effect_of_implements (keys_iff ok i) h
  | own i k => exact effect_of_implements (own_iff ok i k) h
  | read i k => exact effect_of_implements (read_iff ok i k (.object i)) h
  | write i k v => exact effect_of_implements (write_iff ok i k v (.object i)) h

end JsProof.JSCert.Registered.ProxyTransfer
