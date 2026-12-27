import Test262TypedArrayConversionCopy
import Test262TypedArrayConversionIntrinsic
import ObjectArrayCallbackPlan

/-! The single-element fragment of TypedArray constructors, fill, map
and set. The array argument has one dense own element. The callback
reads its closed-over primitive and has no side effects. All temporary
references die before the next iteration. Distinct backing blocks are
fresh local representatives, including the three private SAB pairs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConversion
open Objects DataViews
open TypedArrayFamily (firstFresh)
open ByteConversions (Field Row)
open Values (Datum)

inductive Mutation where
  | indexed | define | fill | set
  deriving Repr, Lean.ToExpr

inductive Action where
  | construct | replace (how : Mutation) | map | copy | shared
  deriving Repr, Lean.ToExpr

def fresh (f : Field) (shared := false) : Device :=
  ⟨TypedArrayInstances.initial,f,shared⟩

theorem room : firstFresh ≤ TypedArrayInstances.initial.next :=
  Nat.le_of_eq TypedArrayInstances.initial_next.symm

theorem available (f : Field) : Live (fresh f) := ordinary room f

inductive Mutates (d : Device) (little : Bool) (x y : Datum) (h k : Bytes) :
    Mutation → Prop where
  | indexed : Written d little x y h k → Mutates d little x y h k .indexed
  | define : accepts {value := some (.primitive x)} = true →
      Written d little x y h k → Mutates d little x y h k .define
  | fill : Method d "fill" → d.array.record.length = some 1 →
      Written d little x y h k → Mutates d little x y h k .fill
  | set : Method d "set" → d.array.record.length = some 1 →
      Written d little x y h k → Mutates d little x y h k .set

theorem mutation (how : Mutation) {f : Field} {x y : Datum} {little : Bool} {h k : Bytes}
    (write : Written (fresh f) little x y h k) :
    Mutates (fresh f) little x y h k how := by
  cases how with
  | indexed => exact .indexed write
  | define => exact .define (value_descriptor _).1 write
  | fill => exact .fill (methods _).1 (TypedArrays.Fixed.length _) write
  | set => exact .set (methods _).2.2 (TypedArrays.Fixed.length _) write

def successor (src : Device) (f : Field) (shared := false) : Device := ⟨src.after,f,shared⟩

structure Copied (little : Bool) (src dst : Device) (x y : Datum) : Prop where
  distinct : src.array.buffer ≠ dst.array.buffer
  types : src.field ≠ dst.field
  length : src.array.record.length = some 1
  entry : Method dst "set"
  transfer : ∃ mid h k last,
    Written src little x mid zeros h ∧
    Written dst little (seed y) (seed y) h k ∧
    src.array.get src.field.format little 0 k = .primitive mid ∧
    Written dst little mid y k last ∧
    src.array.get src.field.format little 0 last = .primitive mid

theorem copy {src dst : Device} {x mid y : Datum}
    (a : Live src) (b : Live dst) (later : dst.prior = src.after)
    (types : src.field ≠ dst.field) (one : src.count = 1)
    (first : Row src.field x mid) (second : Row dst.field mid y) (little : Bool) :
    Copied little src dst x y := by
  have apart : src.array.buffer ≠ dst.array.buffer := by
    change src.array.buffer ≠ dst.prior.next
    rw [later]
    exact Nat.ne_of_lt a.later
  obtain ⟨h,put⟩ := a.write first little zeros
  obtain ⟨k,init⟩ := b.write (seed_survives _ y) little h
  obtain ⟨last,write⟩ := b.write second little k
  have before := (init.distinct apart).trans put.read
  exact ⟨apart,types,src.array.length.trans (congrArg some one),(methods dst).2.2,
    ⟨mid,h,k,last,put,init,before,write,(write.distinct apart).trans before⟩⟩

theorem via_float64 {f : Field} {x y : Datum} (different : f ≠ .float64)
    (correct : Row f x y) (little : Bool) :
    Copied little (fresh .float64) (successor (fresh .float64) f) x y := by
  obtain ⟨mid,start,finish⟩ := through_float64 correct
  have src := available .float64
  exact copy src (ordinary (src.fresh room) _) rfl (Ne.symm different) rfl start finish little

theorem via_shared {f : Field} {x y : Datum} (allow : throughInt f = true)
    (correct : Row f x y) (little lhs rhs : Bool) :
    Copied little (fresh .int32 lhs) (successor (fresh .int32 lhs) f rhs) x y := by
  obtain ⟨mid,start,finish⟩ := through_int32 allow correct
  have src : Live (fresh .int32 lhs) := by
    cases lhs
    · exact available _
    · exact live_shared room (.inr rfl)
  have dst : Live (successor (fresh .int32 lhs) f rhs) := by
    cases rhs
    · exact ordinary (src.fresh room) _
    · exact live_shared (src.fresh room) (.inl allow)
  have one : (fresh .int32 lhs).count = 1 := by cases lhs <;> rfl
  exact copy src dst rfl (Ne.symm (int_shape allow).2.1) one start finish little

-- Only the captured value is returned. Record the complete actual
-- argument list even though the anonymous callback declares no formals.
def invoke (src : Device) (little : Bool) (h : Bytes) : ArrayCallback.Invocation :=
  ⟨.object src.after.next,.undef,
    [src.array.get src.field.format little 0 h,.primitive (.number .posZero),.object src.array.id]⟩

def result (src : Device) : Device :=
  ⟨src.after.push .function,src.field,false⟩

structure Mapped (little : Bool) (src : Device) (x y : Datum) : Prop where
  method : Method src "map"
  species : Species src
  separate : src.array.buffer ≠ (result src).array.buffer
  single : src.array.record.length = some 1
  transfer : ∃ h k,
    Written src little (seed y) (seed y) zeros h ∧
    invoke src little h =
      ⟨.object src.after.next,.undef,[.primitive (seed y),.primitive (.number .posZero),
        .object src.array.id]⟩ ∧
    Written (result src) little x y h k ∧
    src.array.get src.field.format little 0 k = .primitive (seed y)

theorem mapped {f : Field} {x y : Datum} (correct : Row f x y) (little : Bool) :
    Mapped little (fresh f) x y := by
  let src := fresh f
  have parent : Live src := available _
  have next : src.after.next < (src.after.push .function).next := by
    rw [TypedArrayBrands.advances];exact Nat.lt_succ_self _
  have later := Nat.lt_trans parent.later next
  have separate : src.array.buffer ≠ (result src).array.buffer := Nat.ne_of_lt later
  have dst : Live (result src) :=
    ordinary (Nat.le_trans (parent.fresh room) (Nat.le_of_lt next)) _
  obtain ⟨h,init⟩ := parent.write (seed_survives _ y) little zeros
  obtain ⟨k,write⟩ := dst.write correct little h
  refine ⟨(methods src).2.1,species src,separate,src.array.length,
    h,k,init,?_,write,(write.distinct separate).trans init.read⟩
  rw [invoke,init.read]

end JsProof.Test262.TypedArrayConversion
