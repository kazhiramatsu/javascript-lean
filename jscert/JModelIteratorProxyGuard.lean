import JModelIteratorGateEnter
import ObjectIteratorProxyGuard

/-!
Validate method arguments before looking up next. A validation failure instead looks up return and preserves the original abrupt completion over the finalizer heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProxyGate
open Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
open Iteration (Record)
open Iteration.Guard (Context Edition Need Limit)
open IteratorGate (Checked validate validate_eq)
open IteratorReturn (Result optional optional_eq)
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey)
variable {S : Type} {px : Proxies.Hooks S} {ctx : Context S} {i : ObjectId}
  {h t : Heap S} {ed : Edition} {arg : Objects.Value} {need : Need}
abbrev Reader (S : Type) := Key → Code (Heap S) IteratorReturn.Result

def Reads (px : Proxies.Hooks S) (ctx : Context S) (i : ObjectId) (read : Reader S) :=
  ∀ k h, effect (read k) h = Iteration.ProxyGuard.read px ctx i h k

def leave (ctx : Context S) (i : ObjectId) (read : Reader S) (prior : Checked) :
    Code (Heap S) Checked :=
  ((read returnKey).bind (optional ctx.hooks i)).bind fun result => .read fun t =>
    .done (Assignment.Closing.finish prior (result,t)).1

def follow (ctx : Context S) (i : ObjectId) (read : Reader S) :
    Objects.Completion (Option Limit) → Code (Heap S) Checked
  | .normal lim => (read nextKey).bind fun exit =>
    .done (exit.map fun fn => (lim,(⟨i,fn⟩ : Record)))
  | .typeError => leave ctx i read .typeError
  | .throwValue e => leave ctx i read (.throwValue e)

variable {read : Reader S}

theorem leave_eq (ok : Reads px ctx i read) (prior : Checked) (h : Heap S) :
    effect (leave ctx i read prior) h = (Iteration.ProxyGuard.read px ctx i h returnKey).map
      (fun got => Assignment.Closing.finish prior (Assignment.Closing.invoke ctx.hooks i got)) := by
  rw [leave,sequence,sequence,ok]
  cases Iteration.ProxyGuard.read px ctx i h returnKey with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [optional_eq]
    rfl

theorem follow_eq (ok : Reads px ctx i read) (reply : Objects.Completion (Option Limit))
    (h : Heap S) :
    effect (follow ctx i read reply) h = Iteration.ProxyGuard.after px ctx i (reply,h) := by
  cases reply with
  | normal lim =>
    rw [follow,sequence,ok,Iteration.ProxyGuard.after]
    cases Iteration.ProxyGuard.read px ctx i h nextKey with
    | none => rfl
    | some pair => obtain ⟨result,t⟩ := pair; cases result <;> rfl
  | typeError | throwValue => exact leave_eq ok _ _

end JsProof.JSCert.Registered.IteratorProxyGate
