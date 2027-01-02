import JModelProxyKeyOrdinary

/-! Only an affirmative prevention or definition claim requires
the invariant check, on the exact target after the trap. Extensibility
queries validate either Boolean against that post-trap target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Objects.Integrity.Proxy (Hooks honorsDefine finishDefine finishPrevent)
open Objects.Proxies (checked)
open Flow.ProxyEffect (dispatch dispatch_iff)
variable {hooks : Hooks S} {call : Objects.Calls S} {m : ProxyTransfer.Port S}

def approve (target : ObjectId) (test : Object → Bool) (b : Bool) : Code S Bool :=
  if b then Flow.ProxyEffect.check target (fun o _ => test o) true
  else .done (.normal false)

def approved (target : ObjectId) (test : Object → Bool) (b : Bool) (h : Heap S) :
    Option (Outcome S Bool) := do
  if !b then return (.normal false,h)
  let o ← h.node target
  checked (test o) h true

theorem approved_iff (target test b) :
    Implements machine (approve (S:=S) target test b) (approved target test b) := by
  cases b with
  | false => exact Implements.done _
  | true => exact Flow.ProxyEffect.check_iff target (fun o _ => test o) true

def prevent (ops : Hooks S) (m : ProxyTransfer.Port S) (i : ObjectId) : Code S Bool :=
  dispatch ops.base.link i (fun j => m.lookup j .preventExtensions) direct.prevent
    fun f j t => next (ProxyTransfer.respond fun h => ops.prevent h f j t)
      (approve t (fun o => !o.extensible))

theorem prevent_iff (ok : ProxyTransfer.Models m hooks.base call) (i) :
    Implements machine (prevent hooks m i)
      (fun h => Objects.Integrity.Proxy.prevent hooks h i) :=
  dispatch_iff hooks.base .preventExtensions i
    (direct:=direct.prevent) (ordinary:=ordinary.prevent)
    (trapped:=fun h f j t => finishPrevent t (hooks.prevent h f j t))
    (fun j => ok.lookup j .preventExtensions) plain.prevent
    (fun f j t => chain (ProxyTransfer.feeds fun h => hooks.prevent h f j t)
      (fun b => approved_iff t (fun o => !o.extensible) b))

def extensible (ops : Hooks S) (m : ProxyTransfer.Port S) (i : ObjectId) : Code S Bool :=
  dispatch ops.base.link i (fun j => m.lookup j .isExtensible) direct.extensible
    fun f j t => Flow.ProxyEffect.validate t (ProxyTransfer.respond fun h => ops.extensible h f j t)
      (fun o b => o.extensible == b)

theorem extensible_iff (ok : ProxyTransfer.Models m hooks.base call) (i) :
    Implements machine (extensible hooks m i)
      (fun h => Objects.Integrity.Proxy.extensible hooks h i) :=
  dispatch_iff hooks.base .isExtensible i
    (direct:=direct.extensible) (ordinary:=ordinary.extensible)
    (trapped:=fun h f j t => Objects.Proxies.validate t (hooks.extensible h f j t)
      (fun o claim => o.extensible == claim))
    (fun j => ok.lookup j .isExtensible) plain.extensible
    (fun f j t => Flow.ProxyEffect.validate_iff t _
      (ProxyTransfer.feeds fun h => hooks.extensible h f j t))

end JsProof.JSCert.Registered.ProxyKeySequence
