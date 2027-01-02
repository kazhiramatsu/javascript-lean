import JModelProxyQueryFixed
import Test262ProxyQueryCheck

/-! Case labels are tested in order. A missing switch label returns
undefined. The membership handler instead answers a Boolean. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.QueryView
open Objects (Heap ObjectId Outcome Key)
open Objects.Proxies.Presence (keyValue)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Test262.ProxyForward (trapId handlerId targetId)
open Test262.ProxyQuery (Section Program Query Origin Memory Trap View Wanted realm view original)
open Test262.GeneratorMeta (num flag)
open ProxyTransit (V Code Fixed named)
variable {s : Section} {v : View} {h t : Memory} {k : Key} {a : V}
open Test262.ProxyQuery (casesFor member)

def first (k : V) : List (Key × V) → Code Unit V
  | [] => .done (.normal .undef)
  | (name,v) :: rest => .read fun _ =>
    if Test262.Properties.same (keyValue name) k then .done (.normal v)
    else first k rest

def contains (k : V) : List Key → Code Unit V
  | [] => .done (.normal (flag false))
  | name :: rest => .read fun _ =>
    if Test262.Properties.same (keyValue name) k then .done (.normal (flag true))
    else contains k rest

theorem first_row (k rows h) :
    effect (first k rows) h = some (.normal (casesFor k rows),h) := by
  induction rows with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨name,v⟩ := p
    rw [first,casesFor,effect]
    cases Test262.Properties.same (keyValue name) k
    · exact ih
    · rfl

theorem includes (k names h) :
    effect (contains k names) h = some (.normal (flag (member names k)),h) := by
  induction names with
  | nil => rfl
  | cons name rest ih =>
    rw [contains,member,List.any_cons,effect]
    cases Test262.Properties.same (keyValue name) k
    · exact ih
    · rfl

def invoke : Option Trap → List V → Code Unit V
  | some (.switchKey rows),[.object target,k,_] =>
    if target = targetId then first k rows else .blocked "unexpected get target"
  | some (.includes names),[.object target,k] =>
    if target = targetId then contains k names else .blocked "unexpected has target"
  | _,_ => .blocked "unsupported query invocation"

def dispatch (s : Section) : ProxyTransit.Caller Unit :=
  fun id self args =>
    if id = trapId ∧ self = .object handlerId then invoke s.trap args
    else .blocked "unexpected query handler"

end JsProof.JSCert.Registered.QueryView
