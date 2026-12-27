import Test262StringFlagsProperty

/-! A missing lowercase g cuts off protocol lookup. A thrown user error
is observed through its inherited Test262Error constructor in the final
heap. Invoking the native matcher or a fallback is deliberately absent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFlags
open Objects
open Values (Text)
open Strings.Protocol (Input)
open StringScripts (World State Expected)

theorem non_global {a : Input} {s : Text} {scope : Scope} {h t u : World}
    (valid : Strings.nullish a.receiver = false) (subject : a.pattern = .object i)
    (needs : a.method.global = true)
    (re : isRegExp scope h (.object i) = some (.normal true,t))
    (readFlags : read scope t i Strings.Protocol.flags = some (.normal (.primitive (.text s)),u))
    (given : Strings.allowed s = true) (missing : s.contains 103 = false)
    (edition : Strings.Protocol.Edition) :
    Strings.Protocol.Executed edition (ops scope) a h (.typeError,u) := by
  apply Strings.Protocol.run_iff.mp
  rw [Strings.Protocol.flags_first valid subject needs (ops:=ops scope) re]
  change Strings.Protocol.bind (read scope t i Strings.Protocol.flags) _ = _
  rw [readFlags]
  change Strings.Protocol.render _ _ (.primitive (.text s)) u = _
  have coerce : Strings.toText (ops scope).strings u (.primitive (.text s)) =
      some (.normal s,u) := by
    have hit : StringScripts.codec.asText (.primitive (.text s)) = some (.normal s) := by
      change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
      rw [ite_eq_left given]
    exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) hit)
  rw [Strings.Protocol.render]
  change Strings.Protocol.bind (Strings.toText _ _ _) _ = _
  rw [coerce]
  change Strings.Protocol.inspect _ _ s _ = _
  rw [Strings.Protocol.inspect,missing]
  rfl

def observe (out : Strings.Protocol.Result State) : Expected → Bool
  | .harness => match out.1 with
    | .throwValue (.object i) =>
      match StringScripts.lookup out.2 i (PrimitiveHome.key "constructor") with
      | some (.normal (.object j),_) => decide (j = 5)
      | _ => false
    | _ => false
  | .typeError => decide (out.1 = .typeError)
  | .same _ => false

inductive Observed (out : Strings.Protocol.Result State) : Expected → Prop where
  | harness : out.1 = .throwValue (.object i) →
      Get StringScripts.getter out.2 i (PrimitiveHome.key "constructor") (.object i) 3
        (.normal (.object 5),out.2) → Observed out .harness
  | error : out.1 = .typeError → Observed out .typeError

theorem observed (hit : observe out expected = true) : Observed out expected := by
  cases expected with
  | same => cases hit
  | typeError => exact .error (of_decide_eq_true hit)
  | harness =>
    rw [observe] at hit
    split at hit
    next i eq =>
      split at hit
      next j u read =>
        obtain rfl := of_decide_eq_true hit
        have step := StringScripts.lookup_iff.mp read
        have stable : out.2 = u := by
          obtain ⟨_,_,prop⟩ := step
          generalize Option.map _ _ = desc at prop
          cases prop <;> rfl
        subst u
        exact .harness eq step
      next => cases hit
    next => cases hit

def dispatch (r : Realm) (a : Input) (expected : Expected) : Option Realm := do
  let out ← Strings.Protocol.run .es2025 (ops r.scope) a r.heap
  if observe out expected then return {r with heap := out.2} else none

def Dispatched (r : Realm) (a : Input) (expected : Expected) (t : Realm) :=
  StringEdition.Listed a.method ∧
  ∃ out, Strings.Protocol.Executed .es2025 (ops r.scope) a r.heap out ∧
    Observed out expected ∧ t = {r with heap := out.2}

theorem dispatched (ok : dispatch r a expected = some t) : Dispatched r a expected t := by
  obtain ⟨out,ran,finish⟩ := Assign.bind_some_iff.mp ok
  split at finish
  next yes =>
    cases finish
    exact ⟨StringEdition.listed _,out,Strings.Protocol.run_iff.mp ran,observed yes,rfl⟩
  next => cases finish

end JsProof.Test262.StringFlags
