import Test262RegExpIndexCounterValue

/-! A conversion looks up @@toPrimitive before OrdinaryToPrimitive.
Use the usual inherited Object.prototype.valueOf when no own hook
overrides it. User functions require the index object as receiver
and no arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)

def callable (a : Index) (h : World) (v : Objects.Value) : Bool :=
  match v with
  | .object j => (a.select j).isSome || StringScripts.callable h v
  | _ => false

def call (a : Index) (name : String) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  let .object j := fn | none
  match a.select j with
  | some b =>
    if recv = .object a.receiver ∧ args = [] then invoke b name h else none
  | none => StringScripts.call h fn recv args

def ops (a : Index) (name : String) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with strings.conversion := ⟨StringScripts.lookup,callable a,call a name⟩}

theorem own_call (slot : a.select j = some b) (name : String) (h : World) :
    (ops a name).strings.conversion.call h (.object j) (.object a.receiver) [] =
      invoke b name h := by
  change call a name h (.object j) (.object a.receiver) [] = _
  simp only [call,slot]
  rw [ite_eq_left (And.intro trivial trivial)]

theorem own_effect (slot : a.select j = some b)
    (ok : call a name h (.object j) recv args = some out) :
    recv = .object a.receiver ∧ args = [] ∧
    ∃ old t, Update.Executes (b.actionsOn name) b.operation h (.normal old,t) ∧
      out = (.normal (.primitive b.result),t) := by
  simp only [call,slot] at ok
  split at ok
  next yes => exact ⟨yes.1,yes.2,invoked ok⟩
  next => cases ok

theorem fallback_valueOf (free : a.select 2 = none) (inherited : StringScripts.user h 2 = none) :
    call a name h (.object 2) (.object i) [] = some (.normal (.object i),h) := by
  simp only [call,free,StringScripts.call,inherited]; rfl

def place (a : Index) (x : Context) : Option World := put a.heap x.id lastKey (.object a.receiver)

theorem placed (ok : place a x = some t) :
    Objects.Set StringScripts.getter a.heap x.id lastKey (.object a.receiver)
      (.object x.id) 3 (.normal true,t) := written ok

end JsProof.Test262.RegExpIndexCounter
