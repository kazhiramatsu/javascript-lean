import JModelProxyKeyGate

/-! Supply the five integrity methods independently, using the same
handler selection and snapshot rules as the assignment client. -/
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

abbrev Define (S : Type) := ObjectId → ObjectId → ObjectId → Key → Fields → Code S Bool

def Invokes (x : Define S) (hooks : Hooks S) :=
  ∀ f j t k fields, Feeds (x f j t k fields) (fun h => hooks.define h f j t k fields)

def define (ops : Hooks S) (m : ProxyTransfer.Port S) (body : Define S) (i : ObjectId)
    (k : Key) (fields : Fields) : Code S Bool :=
  dispatch ops.base.link i (fun j => m.lookup j .define)
    (fun t => direct.define t k fields)
    fun f j t => next (body f j t k fields) (approve t (fun o => honorsDefine o k fields))

variable {body : Define S}

theorem define_iff (ok : ProxyTransfer.Models m hooks.base call)
    (fire : Invokes body hooks) (i k fields) :
    Implements machine (define hooks m body i k fields)
      (fun h => Objects.Integrity.Proxy.define hooks h i k fields) :=
  dispatch_iff hooks.base .define i
    (direct:=fun t => direct.define t k fields)
    (ordinary:=fun h t => ordinary.define h t k fields)
    (trapped:=fun h f j t => finishDefine t k fields (hooks.define h f j t k fields))
    (fun j => ok.lookup j .define) (fun t => defined t k fields)
    (fun f j t => chain (fire f j t k fields)
      (fun b => approved_iff t (fun o => honorsDefine o k fields) b))

def internal (ops : Hooks S) (m : ProxyTransfer.Port S) (body : Define S) :
    Flow.Integrity.Methods S Empty Empty where
  prevent := prevent ops m
  extensible := extensible ops m
  keys := ProxyTransfer.keys ops.base m
  own := ProxyTransfer.own ops.base m
  define := define ops m body

theorem models (ok : ProxyTransfer.Models m hooks.base call) (fire : Invokes body hooks) :
    Flow.Integrity.Models machine (internal hooks m body) (Objects.Integrity.Proxy.ops hooks) :=
  ⟨prevent_iff ok,extensible_iff ok,ProxyTransfer.keys_iff ok,
    ProxyTransfer.own_iff ok,define_iff ok fire⟩

theorem executed {x : Flow.Integrity.Methods S Empty Empty} {ops : Objects.Integrity.Ops S}
    (ok : Flow.Integrity.Models machine x ops) {h t i task value} :
    Stage (Flow.Integrity.run x i task) h value t ↔
      Objects.Integrity.Runs ops h i task (.normal value,t) :=
  stage.trans ((Flow.Integrity.run_iff ok i task).trans Objects.Integrity.run_iff)

end JsProof.JSCert.Registered.ProxyKeySequence
