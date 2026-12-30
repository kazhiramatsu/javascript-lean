import Test262IntlRelativeMatchLoop
import Test262IntlRelativeRejectProof

/-!
The instance's locale payload is fixed for both calls. Quantify over
every remaining partition algorithm, including arbitrary patterns and
number parts. Use observable reads to compare freshly allocated output arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects


open IntlRelative (Method Execution operations)
open Intl.Relative (Memory Arguments Part heap receiver rangeProto normalize Steps run
  indexed format build built build_preserves separate bounded)
open IntlRelative (branded created executed)

def empty : Memory := ⟨[{},{prototype:=some 0}],()⟩

def Results : Method → Arguments → Arguments → Prop
  | .format,x,y => ∀ data, format data x = format data y
  | .parts,x,y => ∀ data : Intl.Relative.Data,
    let xs := indexed Arrays.maxLength (data x)
    let ys := indexed Arrays.maxLength (data y)
    let first := build empty xs
    let final := build first ys
    empty.nodes.length < first.nodes.length ∧
    Match final empty.nodes.length first.nodes.length xs ∧ ys.length = xs.length

theorem sameResults (m : Method) (a : Arguments) : Results m a a := by
  cases m with
  | format => exact fun _ => rfl
  | parts =>
    intro data
    let ps := indexed Arrays.maxLength (data a)
    let first := build empty ps
    have keep : Intl.Relative.preserves first (build first ps) := build_preserves first ps
    have old : first.node 0 = some {} := build_preserves empty ps rfl
    exact ⟨separate empty ps,compare (keep old) (bounded ..)
      ((built empty ps).keep keep) (built first ps),rfl⟩

structure Agrees (m : Method) (x a y b : Objects.Value) : Prop where
  executions : ∃ left right,
    Execution m x a (.normal left,heap) ∧
    Execution m y b (.normal right,heap) ∧
    left = right ∧ Results m left right

theorem accepted (m : Method) {x u n word name}
    (first : Intl.Relative.Numeric operations heap x (.normal n,heap))
    (second : Intl.Relative.UnitText operations heap u (.normal word,heap))
    (finite : n.isFinite = true) (found : Intl.Relative.singular word = some name) :
    Execution m x u (.normal ⟨n,name⟩,heap) := by
  have steps := Steps.converted (p:=rangeProto) first second
  rw [Intl.Relative.finish,finite,ite_eq_left rfl,found] at steps
  exact executed m steps

theorem agrees {m x a y b args}
    (left : Execution m x a (.normal args,heap)) (right : Execution m y b (.normal args,heap)) :
    Agrees m x a y b := ⟨⟨args,args,left,right,rfl,sameResults m args⟩⟩

end JsProof.Test262.IntlRelativeMatch
