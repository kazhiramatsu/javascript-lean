import FlowClassRegExpSiteInstall
import FlowClassRegExpCursorSetup

/-! Allocate both descriptor and getter when required. Register the
    function atomically with its creation. Definition sees the new callback
    and uses the actual descriptor object's own properties. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.DescriptorEffect (define_iff)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpMatch.SpeciesFlow (reserve)
open PrimitiveHome (key)
open StringScripts (proto)
open StringScripts.StringFlow (allocate)

def attributesPlan : Attribute → Plan ObjectId
  | .data v modifiable =>
    let fields := if modifiable then
      [(key "writable",Descriptor.fresh (.primitive (.flag true))),
       (key "configurable",Descriptor.fresh (.primitive (.flag true)))] else []
    heapCell.embed (allocate (proto 0 ((key "value",.fresh (.primitive v)) :: fields)))
  | .getter b =>
    (heapCell.embed (allocate (proto 0))).bind fun i =>
    (heapCell.embed (allocate {})).bind fun fn => .read fun r =>
    let h := r.heap.setNode i (proto 0 [(key "get",.fresh (.object fn))])
    .write ⟨h,{r.scope with callbacks := (fn,b) :: r.scope.callbacks}⟩ (.done i)

theorem attributes_effect (r : Realm) (a : Attribute) :
    effect (attributesPlan a) r = some (attributes r a) := by
  cases a <;> rfl

def modify (i : ObjectId) (k : Key) (a : ObjectId) : Plan Unit :=
  .read fun t => heapCell.embed <|
    (Flow.DescriptorEffect.define .object (hooks t.scope) (handler t.scope) 3
      (.object i) k (.object a)).bind fun
      | .normal (.object j) => expectTrue (decide (i = j))
      | _ => .blocked "descriptor rejected"

theorem modify_effect (i k a r) :
    effect (modify i k a) r =
      (do
        let (.normal (.object j),h) ← Objects.Properties.defineProperty .object (hooks r.scope)
          r.heap 3 (.object i) k (.object a) | none
        if i = j then return {r with heap := h} else none).map receipt := by
  rw [modify,effect,Flow.Linear.Cell.embedded,sequence]
  change Option.map _ (Option.bind (effect _ r.heap) _) = _
  rw [effect_of_implements (define_iff (hooks := hooks r.scope)
    (handles r.scope) .object 3 (.object i) k (.object a))]
  generalize Objects.Properties.defineProperty _ _ _ _ _ _ _ = result
  rcases result with _ | ⟨(_|j|_)|_|_,h⟩ <;> try rfl
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  by_cases yes : i = j
  · rw [decide_eq_true yes,ite_eq_left yes]; rfl
  rw [decide_eq_false yes,ite_eq_right yes]
  rfl

def definePlan (i : ObjectId) (k : Key) (a : Attribute) : Plan Unit :=
  (attributesPlan a).bind (modify i k)

theorem define_effect (r i k a) :
    effect (definePlan i k a) r = (define r i k a).map receipt := by
  rw [definePlan,sequence,attributes_effect,define,Option.bind_eq_bind,Option.bind_some]
  exact modify_effect ..

end JsProof.Test262.StringFlags.FlagFlow
