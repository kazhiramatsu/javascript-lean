import Test262StringSplitFaultMethods

/-! Empty @@split code returns undefined normally. Both throw
branches produce objects. Only a custom constructor instance can
satisfy the harness equality, even if both messages agree. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)


def find (ms : Methods) : Objects.Value → Option Closure
  | .object id => ms.find? (fun item => item.id == id)
  | _ => none

def body (h : World) : Body → Option (Outcome State Objects.Value)
  | .custom arg => construct h arg
  | .poison => some (StringScripts.raiseError h)
  | .empty => some (.normal .undef,h)

def call (ms : Methods) (h : World) (fnv self : Objects.Value) (args : List Objects.Value) :=
  match find ms fnv with
  | some c => if self = Objects.Value.object c.owner then body h c.body else none
  | none => StringCalls.call h fnv self args

def ops (ms : Methods) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.callable := fun h v => (find ms v).isSome || StringScripts.callable h v
    conversion.call := call ms}

def library (ms : Methods) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops ms}

theorem linked (link : find ms f = some c) (h : World) (args : List Objects.Value) :
    (ops ms).conversion.callable h f = true ∧
    (ops ms).conversion.call h f (Objects.Value.object c.owner) args = body h c.body := by
  change ((find ms f).isSome || _) = true ∧ call ms h f _ _ = _
  rw [call,link]
  dsimp only
  rw [ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem wrong_receiver {v : Objects.Value} (link : find ms f = some c) (h : World) (args : List Objects.Value)
    (bad : v ≠ Objects.Value.object c.owner) :
    (ops ms).conversion.call h f v args = none := by
  change call ms h f v args = _
  rw [call,link]
  dsimp only
  rw [ite_eq_right bad]

theorem thrown (link : find ms f = some c) (code : c.body = .custom msg)
    (ran : (ops ms).conversion.call h f (Objects.Value.object c.owner) args = some out) :
    Constructed h msg out := by
  rw [(linked link h args).2,code] at ran
  exact constructed ran

theorem bypass (link : find ms f = some c) (code : c.body = .empty)
    (h : World) (r limit : Objects.Value) :
    (ops ms).conversion.call h f (Objects.Value.object c.owner) [r,limit] = some (.normal .undef,h) := by
  rw [(linked link h [r,limit]).2,code]
  rfl

def caught (i : ObjectId) : RegExpMatch.Lookup := ⟨i,key "constructor",.object err⟩

theorem test_error_distinct : err ≠ 5 := by decide

end JsProof.Test262.StringSplitFault
