import Test262DateJSONSequenceBodies

/-! Ordinary property access, Object.prototype fallback, and Date.prototype.toJSON use a shared effects heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def getter : Calls Locals := fun i self args h =>
  let failed : Out := (.typeError,{h with extra:={h.extra with invalid:=true}})
  match DateJSONCall.find i h.extra.methods with
  | some a => (perform h i self args a).getD failed
  | none => failed

def read (h : H) (i : ObjectId) (k : Key) (receiver : V) : Option Out := do
  let out ← get getter h i k receiver 4
  guard (!out.2.extra.invalid)
  return out

theorem read_get {h i k receiver out} (ok : read h i k receiver = some out) :
    Get getter h i k receiver 4 out := by
  unfold read at ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp ok
  exact get_iff.mpr (got.trans ((DescriptorScripts.guard_then.mp rest).2))

def tags : Tagging.Operations Locals where
  realm := box
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k v := if k = Tagging.tagKey then read h i (.symbol 1) v else none

theorem different_tags : Key.symbol 1 ≠ Key.symbol DateHintRealm.symbol := by decide

def callable (h : H) : V → Bool
  | .object i => realm.calls i || (DateJSONCall.find i h.extra.methods).isSome
  | _ => false

def invoke (h : H) (fn self : V) (args : List V) : Option Out := do
  let .object i := fn | none
  if i = 15 then
    let .object _ := self | none
    return (.normal self,h)
  if i = 16 then Tagging.run tags h self else do
    let a ← DateJSONCall.find i h.extra.methods
    perform h i self args a

theorem original (h : H) (i : ObjectId) :
    invoke h (.object 15) (.object i) [] = some (.normal (.object i),h) ∧
    Boxing.Executes box h .valueOf (.object i) ⟨.normal i,h,[]⟩ :=
  ⟨rfl,Boxing.run_iff.mp (Boxing.direct_object box h i).2.2⟩

theorem ordinary_tag {h self out} (ok : invoke h (.object 16) self [] = some out) :
    Tagging.Describes tags h self out := by
  exact Tagging.sound ok

def ops : ToJSON.Ops Locals :=
  ⟨box,⟨fun h i k => read h i k (.object i),callable,invoke⟩,DateHintRealm.symbol⟩

end JsProof.Test262.DateJSONSequence
