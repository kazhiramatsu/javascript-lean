import ObjectIntlSubsecondClock
import ObjectIntlNumberRebuildProjection

/-!
An English mm:ss template with either no fraction or a decimal point
and the requested digits. The option name fractionalSecondDigits and the
returned record type fractionalSecond are distinct. Recover all values,
types, indices and lengths on the same dense result heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond
open Sign (Parts part)
open Values (Text)
open Options (ascii field)
open NumberRebuild (formatted reads Reads)
open DatePlain (text ids)

def pieces (minute second : Text) (frac : Option Text) : Parts :=
  [part "minute" minute,part "literal" (ascii ":"),part "second" second] ++
    match frac with
    | none => []
    | some digits => [part "literal" (ascii "."),part "fractionalSecond" digits]

def splitAt (x : Stamp) (s : Setting) : Parts :=
  pieces (pad 2 x.minute) (pad 2 x.second) (fraction x s)

def stringify (x : Stamp) (s : Setting) := formatted (splitAt x s)

theorem size (x s) :
    (splitAt x s).length = if s.digits.isSome then 5 else 3 := by cases s <;> rfl

theorem small (x s) : (splitAt x s).length ≤ Arrays.maxLength := by
  rw [size];split <;> decide

structure Materialized (ps : Parts) : Prop where
  elements : Reads ps
  length : ∀ call, Get call (NumberRebuild.heap ps) 0 Assign.lengthKey (.object 0) 1
    (.normal (.primitive (.number (.ofNat ps.length))),NumberRebuild.heap ps)
  kinds : ∀ k p, ArrayJoin.item ps k = some p → ∀ call,
    Get call (NumberRebuild.heap ps) (k+1) (field "type") (.object (k+1)) 1
      (.normal (text p.1),NumberRebuild.heap ps)

theorem built (x s) : Materialized (splitAt x s) := by
  let ps := splitAt x s
  have indexed := reads (small x s)
  refine ⟨indexed,?_,?_⟩
  · intro call
    have node : (NumberRebuild.heap ps).node 0 =
        some (ArrayJoin.Dense.array id (ids 1 (NumberRebuild.erased ps))) := rfl
    have eq : ps.length = (ids 1 (NumberRebuild.erased ps)).length := by
      rw [DatePlain.length,NumberRebuild.erased,List.length_map]
    change Get call (NumberRebuild.heap ps) 0 Assign.lengthKey (.object 0) 1
      (.normal (.primitive (.number (.ofNat ps.length))),NumberRebuild.heap ps)
    rw [eq]
    exact ⟨_,.own node (d:=Arrays.lengthDesc _ true) rfl,.data⟩
  · intro k p hit call
    exact ⟨_,.own (indexed.indexed _ _ hit).1 rfl,.data⟩

theorem defaults (x : Stamp) : splitAt x .omitted = splitAt x .undef := rfl

end JsProof.Objects.Intl.Subsecond
