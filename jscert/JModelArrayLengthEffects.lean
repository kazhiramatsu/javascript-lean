import JModelArrayLengthVM
import JModelSeries

/-!
Whole calls and observations can be sequenced on the same heap.
The two successful conversions have separate endpoints. A failure at
either endpoint retains the exact conversion heap. The normal decision
reads the own length from the second endpoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLengthVM
open Flow Objects
open Objects.Arrays
open Arrays.SetLength (Methods)
open Properties (Fields)
open RegExpSplit (uint)
variable {S : Type} {h t u z : Heap S} {ops : Methods S} {i j n : ObjectId}
  {d : Fields} {v err : Objects.Value} {x y : Values.Number}
  {f : Calls S} {k : Objects.Key}

def Read (call : Calls S) (h : Heap S) (i : ObjectId) (k : Objects.Key)
    (receiver : Objects.Value) (limit : Nat) (out : Outcome S Objects.Value) :=
  Run (OrdinaryAccess.get (fire call) i k receiver limit) h out

theorem read_iff {out : Outcome S Objects.Value} :
    Read f h i k v n out ↔ Get f h i k v n out := by
  rw [Read,run_iff,Linear.effect_of_implements (OrdinaryAccess.get_iff (dispatched f) _ _ _ _)]
  exact Objects.get_iff.symm

def Gather (hooks : Properties.Hooks S) (fuel i : Nat) (h : Heap S) (ks : List Objects.Key)
    (out : Outcome S Properties.Entries) :=
  Run (DescriptorEffect.collect hooks (fire hooks.call) fuel i ks) h out

theorem gather_iff {hooks : Properties.Hooks S} {ks : List Objects.Key} {out : Outcome S Properties.Entries} :
    Gather hooks n i h ks out ↔ Properties.Collects hooks n i h ks out := by
  rw [Gather,run_iff,Linear.effect_of_implements (DescriptorEffect.collect_iff
    (dispatched hooks.call) _ _ _)]
  exact Properties.collect_iff

theorem converted_iff {code : Strings.Ops S} {out : Outcome S Values.Number} :
    Run (number code v) h out ↔ SetLength.Converted code v h out := by
  rw [run_iff,number_effect]
  exact Strings.coerce_iff

theorem committed_iff {out : Outcome S Bool} :
    Run (commit j i d x y) h out ↔ SetLength.Commits j i d x y h out := by
  rw [run_iff,commit_effect,SetLength.commit_iff]

theorem first_stop (value : d.value = some v)
    (bad : Run (number ops.numbers v) h (.throwValue err,t)) :
    Run (applyFields ops i d) h (.throwValue err,t) :=
  applied_iff.mpr (SetLength.first_abrupt value (converted_iff.mp bad))

theorem second_stop (value : d.value = some v)
    (got : Run (number ops.numbers v) h (.normal x,t))
    (bad : Run (number ops.numbers v) t (.throwValue err,u)) :
    Run (applyFields ops i d) h (.throwValue err,u) :=
  applied_iff.mpr (SetLength.second_abrupt value (converted_iff.mp got) (converted_iff.mp bad))

theorem mismatch (value : d.value = some v)
    (got : Run (number ops.numbers v) h (.normal x,t))
    (again : Run (number ops.numbers v) t (.normal y,u))
    (diff : SetLength.compare x y = false) :
    ∃ e live, Run (applyFields ops i d) h (.throwValue (.object e),live) ∧
      u.node e = none ∧ live.node e = some {prototype := some ops.rangeProto} ∧
      live.extra = u.extra ∧ ∀ j o, u.node j = some o → live.node j = some o := by
  have applied := (applied_iff (ops:=ops) (i:=i)).mpr
    (SetLength.before_validation value (converted_iff.mp got) (converted_iff.mp again) diff)
  obtain ⟨e,live,eq,rest⟩ := SetLength.current_realm ops.rangeProto u
  rw [eq] at applied
  exact ⟨e,live,applied,rest⟩

theorem normal_iff {result : Bool} (value : d.value = some v) :
    Run (applyFields ops i d) h (.normal result,z) ↔
      ∃ first middle second last o old w final,
        Run (number ops.numbers v) h (.normal first,middle) ∧
        Run (number ops.numbers v) middle (.normal second,last) ∧
        SetLength.compare first second = true ∧ last.node i = some o ∧
        lengthOf o = some (old,w) ∧ changeSize o old w d (uint first) = (result,final) ∧
        z = last.setNode i final := by
  rw [applied_iff,SetLength.normal_iff value]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr converted_iff.symm (and_congr converted_iff.symm Iff.rfl)

end JsProof.JSCert.Registered.ArrayLengthVM
