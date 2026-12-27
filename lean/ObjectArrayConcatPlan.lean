import ObjectArrayRange

/-! ECMA-262 (2025) §§23.1.3.2 and 23.1.3.2.1. The species allocation,
symbol lookup, array-brand test, length conversion and indexed steps
can all carry effects. The symbol is supplied by the calling realm.
A sparse segment advances its output cursor even for absent properties. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat

structure Ops (S : Type) where
  range : ArrayRange.Ops S
  spreadSymbol : Nat
  isArray : Heap S → ObjectId → Option (Outcome S Bool)

inductive Chunk where
  | item (v : Value)
  | spread (source len : Nat)
  deriving Repr, DecidableEq

def Chunk.width : Chunk → Nat
  | .item _ => 1
  | .spread _ len => len

def Chunk.jobs (target n : Nat) : Chunk → List ArrayRange.Action
  | .item v => [.create target n v]
  | .spread i len => (List.range len).map fun k => .edit (.copy i target k (n+k))

theorem Chunk.job_count (target n : Nat) (chunk : Chunk) :
    (chunk.jobs target n).length = chunk.width := by
  cases chunk with
  | item => rfl
  | spread => simp only [Chunk.jobs,List.length_map,List.length_range,Chunk.width]

variable {S : Type}

def flag (ops : Ops S) (h : Heap S) (i : Nat) : Value → Option (Outcome S Bool)
  | .primitive .undef => ops.isArray h i
  | v => some (.normal (ArrayCallback.truth v),h)

def spreadable (ops : Ops S) (h : Heap S) (i : Nat) : Option (Outcome S Bool) :=
  (ops.range.edit.base.get h i (.symbol ops.spreadSymbol)).bind fun value =>
    Outcome.bind value fun v t => flag ops t i v

def segment (ops : Ops S) (h : Heap S) : Value → Option (Outcome S Chunk)
  | .object i =>
    (spreadable ops h i).bind fun spread =>
      Outcome.bind spread fun yes t =>
        if yes then
          (ArrayEdit.measure ops.range.edit t i).map
            (Outcome.map fun len => .spread i (ArraySearch.toLength len))
        else some (.normal (.item (.object i)),t)
  | v => some (.normal (.item v),h)

def select (ops : Ops S) (h : Heap S) (n : Nat) (v : Value) : Option (Outcome S Chunk) :=
  (segment ops h v).bind fun decision =>
    Outcome.bind decision fun chunk t =>
      if n + chunk.width ≤ ArraySearch.limit then some (.normal chunk,t)
      else some (.typeError,t)

variable {ops : Ops S} {h t u : Heap S} {i n k target : Nat} {x e : Value} {chunk : Chunk}

theorem object_flag
    (read : ops.range.edit.base.get h i (.symbol ops.spreadSymbol) = some (.normal x,t)) :
    spreadable ops h i = flag ops t i x := by rw [spreadable,read]; rfl

theorem default_brand
    (read : ops.range.edit.base.get h i (.symbol ops.spreadSymbol) = some (.normal .undef,t)) :
    spreadable ops h i = ops.isArray t i := object_flag read

theorem explicit_flag
    (read : ops.range.edit.base.get h i (.symbol ops.spreadSymbol) = some (.normal x,t))
    (defined : x ≠ .undef) : spreadable ops h i = some (.normal (ArrayCallback.truth x),t) := by
  rw [object_flag read]
  cases x with
  | primitive d => cases d <;> first | rfl | exact False.elim (defined rfl)
  | _ => rfl

theorem flag_throws
    (read : ops.range.edit.base.get h i (.symbol ops.spreadSymbol) = some (.throwValue e,t)) :
    segment ops h (.object i) = some (.throwValue e,t) := by
  rw [segment,spreadable,read]
  rfl

theorem unspread (result : spreadable ops h i = some (.normal false,t)) :
    segment ops h (.object i) = some (.normal (.item (.object i)),t) := by
  rw [segment,result]
  rfl

theorem measured {len : ArraySearch.Offset} (spread : spreadable ops h i = some (.normal true,t))
    (size : ArrayEdit.measure ops.range.edit t i = some (.normal len,u)) :
    segment ops h (.object i) = some (.normal (.spread i (ArraySearch.toLength len)),u) := by
  rw [segment,spread]
  dsimp only [Option.bind,Outcome.bind]
  rw [size]
  rfl

theorem overflow (found : segment ops h x = some (.normal chunk,t))
    (large : ArraySearch.limit < n + chunk.width) : select ops h n x = some (.typeError,t) := by
  rw [select,found]
  exact ite_eq_right (Nat.not_le_of_lt large)

theorem selected (ok : select ops h n x = some (.normal chunk,t)) :
    segment ops h x = some (.normal chunk,t) ∧ n + chunk.width ≤ ArraySearch.limit := by
  obtain ⟨⟨answer,after⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
  cases answer with
  | normal c =>
    dsimp only [Outcome.bind] at rest
    split at rest
    · next fits => cases rest; exact ⟨seen,fits⟩
    · cases rest
  | _ => cases rest

theorem copy_hole (hole : ArrayEdit.probe ops.range.edit h i k = some (.normal none,t)) :
    ArrayRange.Action.perform ops.range h (.edit (.copy i target k (n+k))) =
      some (.normal (),t) := ArrayEdit.copy_hole hole

theorem copy_value (seen : ArrayEdit.probe ops.range.edit h i k = some (.normal (some x),t)) :
    ArrayRange.Action.perform ops.range h (.edit (.copy i target k (n+k))) =
      ops.range.edit.create t target (n+k) x := ArrayEdit.copy_value seen

end JsProof.Objects.ArrayConcat
