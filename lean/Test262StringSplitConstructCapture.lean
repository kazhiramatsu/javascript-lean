import Test262StringSplitConstructRealm

/-! The function expression captures the constructor parameter by
reference. No admitted statement mutates that binding. Both default
hint conversions occur before the string branch of addition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitConstruct
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey)

open StringScripts (operations)
open Compound (Arithmetic Binary calculate calculate_iff Calculated)

def text (s : Text) := Objects.Value.primitive (.text s)

def join : Binary → Objects.Value → Objects.Value → Option (Objects.Completion Objects.Value)
  | .add,x,.primitive (.text suffix) => do
    let .normal s ← operations.codec.asText x | none
    guard (Strings.allowed (s ++ suffix))
    return .normal (text (s ++ suffix))
  | _,_,_ => none

def arithmetic : Arithmetic State :=
  ⟨operations.conversion,operations.toPrimitive,fun _ => none,join⟩

def expression (x : Captured) (h : World) :=
  calculate arithmetic .add h (.primitive x.param) (text x.suffix)

def call (x : Captured) (h : World) (f self : Objects.Value) (args : List Objects.Value) :=
  if f = Objects.Value.object x.stringify then
    if self = Objects.Value.object x.owner ∧ args = [] then expression x h else none
  else if f = Objects.Value.object x.valueOf then some (StringScripts.raiseError h)
  else StringCalls.call h f self args

def ops (x : Captured) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.callable := fun h f => decide (f = .object x.stringify ∨ f = .object x.valueOf)
      || StringScripts.callable h f
    conversion.call := call x}

def library (x : Captured) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops x}

theorem invoked {x : Captured}
    (ran : (ops x).conversion.call h (.object x.stringify) self args = some out) :
    self = .object x.owner ∧ args = [] ∧
    Calculated arithmetic .add h (.primitive x.param) (text x.suffix) out := by
  change call _ _ _ _ _ = _ at ran
  rw [call,ite_eq_left rfl] at ran
  split at ran
  next ok => exact ⟨ok.1,ok.2,calculate_iff.mp ran⟩
  next => cases ran

theorem poison {x : Captured} (different : x.stringify ≠ x.valueOf) (h : World) :
    (ops x).conversion.call h (.object x.valueOf) (.object x.owner) [] =
      some (StringScripts.raiseError h) := by
  have ne : Objects.Value.object x.valueOf ≠ .object x.stringify :=
    fun eq => different (Objects.Value.object.inj eq).symm
  change call _ _ _ _ _ = _
  rw [call,ite_eq_right ne,ite_eq_left rfl]

theorem captured_undefined (h : World) :
    Calculated arithmetic .add h .undef (text [])
      (.normal (text (Assignments.ascii "undefined")),h) :=
  calculate_iff.mp rfl

end JsProof.Test262.StringSplitConstruct
