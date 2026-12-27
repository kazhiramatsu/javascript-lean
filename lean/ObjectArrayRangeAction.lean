import ObjectArrayRangeSetup

/-! The two lower and upper tests of reverse happen before either
write. Existing elements are read immediately after their own presence
test. When one is missing the order of Set and Delete depends on which
side is absent. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayRange

variable {S : Type}

def writePair (ops : ArrayEdit.Ops S) (h : Heap S) (i lo hi : Nat) :
    Option Value → Option Value → Option (Outcome S Unit)
  | none,none => some (.normal (),h)
  | some a,some b =>
    (ops.put h i (Assign.indexKey lo) b).bind fun first =>
      Outcome.bind first fun _ t => ops.put t i (Assign.indexKey hi) a
  | none,some b =>
    (ops.put h i (Assign.indexKey lo) b).bind fun first =>
      Outcome.bind first fun _ t => ops.erase t i (Assign.indexKey hi)
  | some a,none =>
    (ops.erase h i (Assign.indexKey lo)).bind fun first =>
      Outcome.bind first fun _ t => ops.put t i (Assign.indexKey hi) a

def exchange (ops : ArrayEdit.Ops S) (h : Heap S) (i lo hi : Nat) :
    Option (Outcome S Unit) :=
  (ArrayEdit.probe ops h i lo).bind fun lower =>
    Outcome.bind lower fun a t =>
      (ArrayEdit.probe ops t i hi).bind fun upper =>
        Outcome.bind upper fun b u => writePair ops u i lo hi a b

def Action.perform (ops : Ops S) (h : Heap S) : Action → Option (Outcome S Unit)
  | .edit a => a.perform ops.edit h
  | .exchange i lo hi => ArrayRange.exchange ops.edit h i lo hi
  | .dense i target k j =>
    (ops.edit.base.get h i (Assign.indexKey k)).bind fun read =>
      Outcome.bind read fun value t => ops.edit.create t target j value
  | .create target k v => ops.edit.create h target k v

variable {ops : Ops S} {h t u : Heap S} {i lo hi target : Nat} {x y e : Value}
  {base : ArrayEdit.Ops S} {lower upper : Option Value}

theorem ordered (left : ArrayEdit.probe base h i lo = some (.normal lower,t))
    (right : ArrayEdit.probe base t i hi = some (.normal upper,u)) :
    exchange base h i lo hi = writePair base u i lo hi lower upper := by
  rw [exchange,left]
  dsimp only [Option.bind,Outcome.bind]
  rw [right]

theorem lower_abrupt (left : ArrayEdit.probe base h i lo = some (.throwValue e,t)) :
    exchange base h i lo hi = some (.throwValue e,t) := by rw [exchange,left]; rfl

theorem upper_abrupt (left : ArrayEdit.probe base h i lo = some (.normal lower,t))
    (right : ArrayEdit.probe base t i hi = some (.throwValue e,u)) :
    exchange base h i lo hi = some (.throwValue e,u) := by
  rw [exchange,left]
  dsimp only [Option.bind,Outcome.bind]
  rw [right]

theorem both_present (moved : base.put h i (Assign.indexKey lo) y = some (.normal (),t)) :
    writePair base h i lo hi (some x) (some y) = base.put t i (Assign.indexKey hi) x := by
  rw [writePair,moved]
  rfl

theorem lower_missing (moved : base.put h i (Assign.indexKey lo) y = some (.normal (),t)) :
    writePair base h i lo hi none (some y) = base.erase t i (Assign.indexKey hi) := by
  rw [writePair,moved]
  rfl

theorem upper_missing (erased : base.erase h i (Assign.indexKey lo) = some (.normal (),t)) :
    writePair base h i lo hi (some x) none = base.put t i (Assign.indexKey hi) x := by
  rw [writePair,erased]
  rfl

theorem both_missing : writePair base h i lo hi none none = some (.normal (),h) := rfl

theorem denied_delete (first : base.put h i (Assign.indexKey lo) y = some (.normal (),t))
    (no : base.erase t i (Assign.indexKey hi) = some (.typeError,u)) :
    writePair base h i lo hi none (some y) = some (.typeError,u) :=
  (lower_missing first).trans no

theorem denied_write (first : base.erase h i (Assign.indexKey lo) = some (.normal (),t))
    (no : base.put t i (Assign.indexKey hi) x = some (.typeError,u)) :
    writePair base h i lo hi (some x) none = some (.typeError,u) :=
  (upper_missing first).trans no

theorem dense_read (read : ops.edit.base.get h i (Assign.indexKey lo) = some (.normal x,t)) :
    Action.perform ops h (.dense i target lo hi) = ops.edit.create t target hi x := by
  rw [Action.perform,read]
  rfl

theorem dense_abrupt (read : ops.edit.base.get h i (Assign.indexKey lo) = some (.throwValue e,t)) :
    Action.perform ops h (.dense i target lo hi) = some (.throwValue e,t) := by
  rw [Action.perform,read]
  rfl

theorem hole_fills (read : ops.edit.base.get h i (Assign.indexKey lo) = some (.normal .undef,t)) :
    Action.perform ops h (.dense i target lo hi) = ops.edit.create t target hi .undef :=
  dense_read read

theorem hole_moves (missing : ops.edit.base.has h i (Assign.indexKey lo) = some (.normal false,t)) :
    Action.perform ops h (.edit (.move i lo hi)) = ops.edit.erase t i (Assign.indexKey hi) := by
  change ArrayEdit.Action.perform ops.edit h (.move i lo hi) = _
  apply ArrayEdit.move_hole
  exact ArrayEdit.absent missing

end JsProof.Objects.ArrayRange
