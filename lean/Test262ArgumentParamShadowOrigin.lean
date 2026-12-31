import Test262ArgumentsState
import Test262ParameterScopeEnvironment
import ObjectFunctionSurface

/-! ECMA-262 §10.2.11. A non-simple parameter list requires an
unmapped arguments object even in sloppy code. A default lexical
arrow receives no new arguments object. The mode below selects the
unmapped descriptor layout only. The function body remains sloppy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

def argumentId : ObjectId := DescriptorScripts.fresh.nodes.length
def heap :=
  let (i,t) := DescriptorScripts.fresh.allocate
    (Arguments.visible DescriptorScripts.root [])
  ArgumentScripts.installMethods true {t with extra:={t.extra with
    argumentObjects:=i::t.extra.argumentObjects}} i

def Created :=
  ∃ h, DescriptorScripts.actuals DescriptorScripts.fresh [] =
    some (.normal (.object argumentId),h) ∧
    heap = ArgumentScripts.installMethods true h argumentId ∧
    DescriptorScripts.fresh.node argumentId = none ∧
    ∃ o, heap.node argumentId = some o ∧
      o.own (key "length") = some (Arguments.size 0) ∧
      ∃ thrower, o.own ArgumentScripts.calleeKey =
        some (.accessor (some thrower) (some thrower) false false)

theorem created : Created :=
  ⟨_,rfl,rfl,rfl,_,rfl,rfl,_,rfl⟩

inductive Cell where
  | value (v : V)
  | arrow (c : Closure)

def captured : Closure := ⟨parameters,"arguments"⟩
abbrev Frame := List (String × Cell)

def params (id : ObjectId) : Frame :=
  [("h",.arrow captured),("arguments",.value (.object id))]

structure Activation where
  parameter : Frame
  body : Frame

def frame (a : Activation) : Region → Frame
  | .parameter => a.parameter
  | .variable => a.body
  | .global => []

def lookup (a : Activation) (x : String) : Chain → Option Cell
  | [] => none
  | r::rs => match Defaults.lookup x (frame a r) with
    | some c => some c
    | none => lookup a x rs

inductive Resolution (a : Activation) (x : String) : Chain → Region → Cell → Prop where
  | here : Defaults.lookup x (frame a r) = some c → Resolution a x (r::rs) r c
  | parent : Defaults.lookup x (frame a r) = none → Resolution a x rs u c →
      Resolution a x (r::rs) u c

theorem resolution {a x chain c} (ok : lookup a x chain = some c) :
    ∃ region, Resolution a x chain region c := by
  induction chain with
  | nil => cases ok
  | cons r rs ih =>
    unfold lookup at ok
    cases hit : Defaults.lookup x (frame a r) with
    | none =>
      rw [hit] at ok
      obtain ⟨u,proof⟩ := ih ok
      exact ⟨u,.parent hit proof⟩
    | some v =>
      rw [hit] at ok
      cases ok
      exact ⟨r,.here hit⟩

end JsProof.Test262.ArgumentParamShadow
