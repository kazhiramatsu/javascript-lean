import Test262DateFieldRealm
import ObjectExoticPrimitive
import ObjectLineage

/-!
A number hint first calls inherited Object.prototype.valueOf. That
operation returns the receiver, so OrdinaryToPrimitive calls the
literal's toString next, with the original receiver and no arguments.
Only this second call can run user code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldRealm
open Objects Objects.Dates
open GeneratorMeta (V)
open Objects.Conversion (Attempts Ordinary candidate)

abbrev Handler (S : Type) := Heap S → Outcome S V

def inert : Calls S := fun _ _ _ h => (.typeError,h)

def ops (i f : ObjectId) (act : Handler S) : Conversion.Operations S where
  get h j k := get inert h j k (.object j) 2
  callable _ v := decide (v = .object 9 ∨ v = .object f)
  call h v self args := if self = .object i ∧ args = [] then
    if v = .object 9 then some (.normal self,h)
    else if v = .object f then some (act h)
    else none
    else none

variable {w : World S} {i f : ObjectId}

theorem firstResult (h : Heap S) (i : ObjectId) (r : Boxing.Realm S) :
    Lineage.coerce r h (.object i) = some (.normal i,h) := rfl

theorem inherited (pre : Ready w) (obj : Handle w i f) (act : Handler S) :
    Attempts (ops i f act) w.heap i Conversion.valueOfKey (.normal none,w.heap) := by
  have value : Get inert w.heap i Conversion.valueOfKey (.object i) 2
      (.normal (.object 9),w.heap) :=
    ⟨_,.parent obj.node rfl rfl (.own pre.object rfl),.data⟩
  refine Attempts.called (t := w.heap) (v := .object 9)
    (out := (.normal (.object i),w.heap)) (get_iff.mp value) ?_ ?_
  · exact decide_eq_true (.inl rfl)
  · unfold ops
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left rfl]

theorem second (pre : Ready w) (obj : Handle w i f) (act : Handler S) :
    Conversion.Exotic.Converts (ops i f act) 0 w.heap (some .number) (.object i)
      (Conversion.finish ((act w.heap).map candidate)) := by
  have absent : Get inert w.heap i (.symbol 0) (.object i) 2 (.normal .undef,w.heap) :=
    ⟨_,.parent obj.node rfl rfl (.missing pre.object rfl rfl),.absent⟩
  have method : Get inert w.heap i Conversion.toStringKey (.object i) 2
      (.normal (.object f),w.heap) := ⟨_,.own obj.node rfl,.data⟩
  refine Conversion.Exotic.FromObject.fallback (method := .undef) (t := w.heap)
    (get_iff.mp absent) rfl ?_
  refine Ordinary.fallback (t := w.heap) (hint := .number) (inherited pre obj act) ?_
  refine Attempts.called (t := w.heap) (v := .object f) (get_iff.mp method) ?_ ?_
  · exact decide_eq_true (.inr rfl)
  · have diff : Objects.Value.object f ≠ .object 9 := by
      intro eq;cases eq;exact obj.fresh rfl
    unfold ops
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_right diff,ite_eq_left rfl]

end JsProof.Test262.DateFieldRealm
