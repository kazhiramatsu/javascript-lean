import Test262RegExpExecOrderConvert
import ObjectRegExpContextEntry
import ObjectRegExpArrayOrigin

/-! A receiver from a successful literal allocation already carries the
brand. ToString can abort before the receiver's cursor is even read.
On normal conversion the matcher still performs ToLength for plain
non-global patterns before selecting its start. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)
open Outcome (after Follows)
open RegExpCore (AnswerId)

def applyExec (ms : List Method) (a : Active) (h : World) (arg : Objects.Value) :=
  after (Strings.toText (ops ms).strings h arg) fun text t =>
    RegExpContext.run (ops ms) a.code.rule t a.id text

def Ran (ms : List Method) (a : Active) (h : World) (arg : Objects.Value)
    (out : Outcome State AnswerId) :=
  Follows (Strings.Coerced (ops ms).strings h arg .string (ops ms).strings.codec.asText)
    (fun s t => RegExpContext.Executed (ops ms) a.code.rule t a.id s) out

theorem exec_iff : applyExec ms a h arg = some out ↔ Ran ms a h arg out :=
  Outcome.after_iff (fun _ => Strings.coerce_iff) (fun _ _ => RegExpContext.run_iff)

theorem argument_abrupt (failure : Strings.toText (ops ms).strings h arg =
    some (.throwValue err,t)) (a : Active) :
    applyExec ms a h arg = some (.throwValue err,t) := by
  rw [applyExec,failure]
  rfl

theorem captured (hit : Ran ms a h arg (.normal (some i),t)) :
    RegExpArrayResult.Origin 1 i t := by
  cases hit with
  | normal _ executed =>
    cases executed.2 with
    | normal _ converted =>
      cases converted with
      | normal _ chosen =>
        obtain ⟨_,_,commit⟩ := chosen
        exact RegExpArrayResult.committed commit

def call (ms : List Method) (a : Active) (h : World)
    (fn : ObjectId) (recv : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  if fn = builtinExec ∧ recv = .object a.id then
    let [arg] := args | none
    RegExpUnit.expose (applyExec ms a h arg)
  else none

def Presented (ms : List Method) (a : Active) (h : World) (arg : Objects.Value)
    (out : Outcome State Objects.Value) :=
  Follows (Ran ms a h arg) (fun v t u => (.normal (RegExpUnit.external v),t) = u) out

theorem presented : call ms a h builtinExec (.object a.id) [arg] = some out ↔
    Presented ms a h arg out := by
  rw [call,ite_eq_left (And.intro rfl rfl)]
  exact Outcome.after_iff (fun _ => exec_iff) (fun _ _ => Option.some.injEq _ _ |>.to_iff)

theorem array_origin (yes : Presented ms a h arg (.normal (.object i),t)) :
    RegExpArrayResult.Origin 1 i t := by
  cases yes with
  | @normal v _ _ run done =>
    cases v with
    | none => cases done
    | some j => cases done; exact captured run

end JsProof.Test262.RegExpExecOrder
