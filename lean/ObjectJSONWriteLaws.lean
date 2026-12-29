import ObjectJSONWriteMachine

/-! Consequences of ordered effects, cycles and omitted values.
Only ancestors are active. A sibling never inherits a prior child's
stack and its read starts from the heap left by that child. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONWrite
open Values (Text)
open Reviver (Through)

variable {S : Type} {ops : Ops S} {visit : Visit S} {frame : Frame} {s : Heap S}

theorem repeats_iff (i : ObjectId) (xs : List ObjectId) :
    repeats i xs = true ↔ i ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun no => by cases no),(fun no => by cases no)⟩
  | cons j rest ih =>
    change (decide (i = j) || repeats i rest) = true ↔ _
    rw [List.mem_cons]
    by_cases eq : i = j
    · rw [decide_eq_true eq]
      exact ⟨fun _ => .inl eq,fun _ => rfl⟩
    · rw [decide_eq_false eq]
      exact ⟨fun h => .inr (ih.mp h),fun h => ih.mpr (h.resolve_left eq)⟩

theorem cycle {id} (busy : id ∈ frame.stack) (array : Bool) (s : Heap S) :
    Container ops visit frame id array s (.typeError,s) := by
  rw [Container,ite_eq_left ((repeats_iff _ _).mpr busy)]

theorem nested_cycle {id} (s : Heap S) (array : Bool) :
    Container ops visit (frame.inside id) id array s (.typeError,s) :=
  cycle (List.Mem.head _) array s

theorem first_throw {array i k ks err t}
    (abrupt : visit frame s i k (.throwValue err,t)) :
    Members visit frame i array (k::ks) s (.throwValue err,t) := Through.throw abrupt

theorem next_throw {array i k l ks err t x u}
    (first : visit frame s i k (.normal x,t))
    (second : visit frame t i l (.throwValue err,u)) :
    Members visit frame i array (k::l::ks) s (.throwValue err,u) :=
  Through.normal first (Through.throw (first_throw second))

theorem property_throws {n i k err t}
    (read : ops.getV s (.object i) k = some (.throwValue err,t)) :
    Trace ops (n+1) frame s i k (.throwValue err,t) :=
  Through.throw (Through.throw read)

theorem conversion_throws {n i k err t v u}
    (read : ops.getV s (.object i) k = some (.normal v,t))
    (abrupt : Hook ops k v t (.throwValue err,u)) :
    Trace ops (n+1) frame s i k (.throwValue err,u) :=
  Through.throw (Through.normal read (Through.throw abrupt))

theorem replacer_throws {n i k err t v u f x w}
    (set : frame.settings.filter = .call f)
    (read : ops.getV s (.object i) k = some (.normal v,t))
    (converted : Hook ops k v t (.normal x,u))
    (abrupt : ops.call u f (.object i) [.primitive (.text k),x] = some (.throwValue err,w)) :
    Trace ops (n+1) frame s i k (.throwValue err,w) := by
  rw [Trace,Prepare,set]
  exact Through.throw (Through.normal read (Through.normal converted (Through.throw abrupt)))

theorem bigint_after_conversion {n i k t x}
    (prepared : Prepare ops frame.settings.filter s i k (.normal (.value (.primitive (.big x))),t)) :
    Trace ops (n+1) frame s i k (.typeError,t) := Through.normal prepared rfl

theorem absent_property (k gap : Text) :
    part false gap k none = [] ∧ part true gap k none = [jsonNull] := ⟨rfl,rfl⟩

theorem nonfinite {v : Values.Number} (bad : v.isFinite = false) :
    atom ops s (.number v) = token s jsonNull := by
  rw [atom,bad]
  rfl

theorem emitted_string {units t}
    (ok : atom ops s (.text units) = some (.normal (some t),s)) : Quoted units t := by
  rw [atom,token] at ok
  split at ok
  · cases ok; exact quoted_correct units
  · cases ok

end JsProof.Objects.JSONWrite
