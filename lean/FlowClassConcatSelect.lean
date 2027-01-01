import FlowClassRangeWalk
import ObjectArrayConcatStream
import ObjectArrayConcatStop

/-! Spreadability is read before testing the array brand. Only spread
    sources need a length read and conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ConcatSchedule
open Objects
open Objects.ArrayConcat (Ops Chunk)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  range : RangeSchedule.Methods S Q R
  symbol : Nat
  isArray : ObjectId → Code S Q R Bool

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  range : RangeSchedule.Models sys m.range ops.range
  symbol : m.symbol = ops.spreadSymbol
  isArray : ∀ i, Implements sys (m.isArray i) (fun h => ops.isArray h i)

variable {m : Methods S Q R} {ops : Ops S}

def flag (m : Methods S Q R) (i : ObjectId) : Objects.Value → Code S Q R Bool
  | .primitive .undef => m.isArray i
  | v => .done (.normal (ArrayCallback.truth v))

theorem flag_iff (ok : Models sys m ops) (i v) :
    Implements sys (flag m i v) (fun h => ArrayConcat.flag ops h i v) := by
  cases v with
  | primitive d =>
    cases d with
    | undef => exact ok.isArray i
    | _ => exact Implements.done _
  | _ => exact Implements.done _

def spreadable (m : Methods S Q R) (i : ObjectId) : Code S Q R Bool :=
  next (m.range.edit.base.get i (.symbol m.symbol)) (flag m i)

theorem spreadable_iff (ok : Models sys m ops) (i) :
    Implements sys (spreadable m i) (fun h => ArrayConcat.spreadable ops h i) := by
  intro h out t
  rw [spreadable,ok.symbol]
  exact chain (ok.range.edit.base.get i _) fun v => flag_iff ok i v

def segment (m : Methods S Q R) : Objects.Value → Code S Q R Chunk
  | .object i =>
    next (spreadable m i) fun yes =>
      if yes then Coercion.transform (EditSchedule.measure m.range.edit i)
        (Outcome.map fun len => Chunk.spread i (ArraySearch.toLength len))
      else .done (.normal (.item (.object i)))
  | v => .done (.normal (.item v))

theorem segment_iff (ok : Models sys m ops) (v) :
    Implements sys (segment m v) (fun h => ArrayConcat.segment ops h v) := by
  cases v with
  | object i =>
    intro h out t
    let toChunk := fun len => Chunk.spread i (ArraySearch.toLength len)
    refine chain
      (k := fun yes => if yes then Coercion.transform (EditSchedule.measure m.range.edit i)
        (Outcome.map toChunk) else .done (.normal (.item (.object i))))
      (g := fun yes u => if yes then (ArrayEdit.measure ops.range.edit u i).map (Outcome.map toChunk)
        else some (.normal (.item (.object i)),u))
      (spreadable_iff ok i) ?_
    intro yes
    cases yes with
    | true => exact ObjectEffect.map (EditSchedule.measure_iff ok.range.edit i) (Outcome.map toChunk)
    | false => exact Implements.done (Objects.Completion.normal (Chunk.item (.object i)))
  | _ => exact Implements.done _

def select (m : Methods S Q R) (n : Nat) (v : Objects.Value) : Code S Q R Chunk :=
  next (segment m v) fun chunk =>
    if n + chunk.width ≤ ArraySearch.limit then .done (.normal chunk) else .done .typeError

theorem select_iff (ok : Models sys m ops) (n v) :
    Implements sys (select m n v) (fun h => ArrayConcat.select ops h n v) := by
  intro h out t
  refine chain
    (k := fun chunk => if n + chunk.width ≤ ArraySearch.limit then .done (.normal chunk)
      else .done .typeError)
    (g := fun chunk u => if n + chunk.width ≤ ArraySearch.limit then some (.normal chunk,u)
      else some (.typeError,u))
    (segment_iff ok v) ?_
  intro c u a w
  dsimp only
  by_cases small : n + c.width ≤ ArraySearch.limit
  · rw [ite_eq_left small,ite_eq_left small]
    exact Implements.done _
  rw [ite_eq_right small,ite_eq_right small]
  exact Implements.done _

end JsProof.Flow.ConcatSchedule
