import Test262HTMLDDAReflectBase
import ObjectStringHintKey

/-! ToPropertyKey precedes both ToPropertyDescriptor and the proxy
operations. The key throws before either continuation can run.
Parameterizing the remaining behavior also excludes incidental effects
of the handler's nested get trap on this path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V)
open Conversion

def sourceKey :=
  (row Conversion.toStringKey (.object fnA)).put Conversion.valueOfKey (.fresh (.object fnB))
def source := realm sourceKey

def conversion (str val : V) : Conversion.Operations Seen where
  get := fun h i k => Objects.get noCall h i k (.object i) h.nodes.length
  callable := fun _ x => decide (x = .object fnA ∨ x = .object fnB)
  call := fun h fn receiver args =>
    if receiver = .object target ∧ args = [] then
      if fn = .object fnA then some (.throwValue str,h)
      else if fn = .object fnB then some (.throwValue val,h)
      else none
    else none

def hook := Symbols.Constant.toPrimitive.id

abbrev Continuation := World → Key → Option (Reply × World)

def beforeTarget (str val : V) (after : Continuation) : Option (Reply × World) := do
  let (answer,h) ← StringKey.run (fun _ => none) (conversion str val) hook source
    (.object target)
  match answer with
  | .throwValue x => return (.thrown x,h)
  | .typeError => return (.typeError,h)
  | .normal k => after h k

def NotReached (str val : V) :=
  StringKey.Converts (fun _ => none) (conversion str val) hook source (.object target)
    (.throwValue str,source) ∧
  ∀ k, beforeTarget str val k = some (.thrown str,source)

theorem conversion_first (str val : V) : NotReached str val :=
  by
    have e : StringKey.run (fun _ => none) (conversion str val) hook source
        (.object target) = some (.throwValue str,source) := rfl
    refine ⟨StringKey.run_iff.mp e,?_⟩
    intro k
    rw [beforeTarget,e]
    rfl

def coercion (first str val : V) : Option Replies := do
  let (r,_) ← beforeTarget str val (fun h _ => some (.thrown first,h))
  return [r]

theorem exclusive (first str val : V) : coercion first str val = some [.thrown str] := by
  rw [coercion,(conversion_first str val).2]
  rfl

end JsProof.Test262.HTMLDDAReflect
