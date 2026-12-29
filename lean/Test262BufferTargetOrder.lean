import Test262BufferTargetRequest

/-!
For arbitrary resource policy and admitted integer sizes, a thrown prototype
getter cannot be replaced by an allocation error. A contradictory bound is
checked first only when it actually occurs in the arguments list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferTarget
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


def afterGet (r : Build.Request) :=
  mark (mark (setup r) .getPrototype) .callPrototype

theorem safe_length (r : Build.Request) (h : Build.State)
    (ok : n ≤ ArraySearch.limit) :
    Converted r (.primitive (.number (.ofNat n))) h (.ok n,h) := by
  apply convert_iff.mp
  change index (.ofNat n) h = _
  rw [index,DataViews.index_natural ok]

theorem omitted (r : Build.Request) (noneGiven : r.options = .omitted) :
    CheckedMax r (setup r) (.ok none,setup r) := by
  unfold CheckedMax
  rw [noneGiven]
  rfl

theorem poison (r : Build.Request) (bound : r.target = .throwsDummy) :
    Selected r (setup r) (.error (.thrown dummyError),afterGet r) := by
  apply prototype_iff.mp
  obtain ⟨s,t,x,m⟩ := r
  change t = _ at bound
  subst t
  rfl

/-- The host decision can even be undefined for the queried size.
The getter raises a user exception before requesting any memory. -/
theorem no_allocation (host : Host) (s : Bool) (n : Nat) (safe : n ≤ ArraySearch.limit) :
    let r := args s .throwsDummy (.single n)
    Created host r (.error (.thrown dummyError),afterGet r) := by
  let r := args s .throwsDummy (.single n)
  exact .present (by intro bad;cases bad)
    (.resumed (safe_length r _ safe)
      (.resumed (omitted r rfl)
        (.allowed (Nat.le_refl n) (.failed (poison r rfl)))))

theorem declared_only (host : Host) (s : Bool) (n m : Nat) :
    let r := args s .throwsDummy (.unused n m)
    Created host r (.error (.thrown dummyError),afterGet r) := by
  let r := args s .throwsDummy (.unused n m)
  have empty : Converted r (r.length.value 0) (setup r) (.ok 0,setup r) :=
    convert_iff.mp rfl
  exact .present (by intro bad;cases bad)
    (.resumed empty (.resumed (omitted r rfl)
      (.allowed (Nat.le_refl 0) (.failed (poison r rfl)))))

theorem read_limit (s : Bool) (target : Target) (n m : Nat) (safe : m ≤ ArraySearch.limit) :
    let r := args s target (.fields n m)
    CheckedMax r (setup r) (.ok (some m),mark (setup r) .getMax) := by
  let r := args s target (.fields n m)
  let t := mark (setup r) .getMax
  have seen : convert r (.primitive (.number (.ofNat m))) t = some (.ok m,t) :=
    convert_iff.mpr (safe_length _ _ safe)
  apply max_iff.mp
  change next (convert r (.primitive (.number (.ofNat m))) t)
      (fun v h => some (Except.ok (some v),h)) = _
  rw [seen];rfl

theorem comparison (host : Host) (s : Bool) (target : Target) (available : target ≠ .absent)
    (n m : Nat) (safe : n ≤ ArraySearch.limit)
    (bad : m < n) :
    let r := args s target (.fields n m)
    Created host r (.error .range,mark (setup r) .getMax) := by
  let r := args s target (.fields n m)
  have accepted : m ≤ ArraySearch.limit := Nat.le_trans (Nat.le_of_lt bad) safe
  exact .present available
    (.resumed (safe_length r _ safe) (.resumed (read_limit s target n m accepted)
      (.incompatible (Nat.not_le_of_lt bad))))

theorem different (host : Host) (s : Bool) {n m : Nat} (safe : n ≤ ArraySearch.limit)
    (bad : m < n) :
    let passed := args s .throwsDummy (.fields n m)
    let unused := args s .throwsDummy (.unused n m)
    create host passed = some (.error .range,mark (setup passed) .getMax) ∧
    create host unused = some (.error (.thrown dummyError),afterGet unused) :=
  ⟨create_iff.mpr (comparison host s .throwsDummy (by decide) n m safe bad),
    create_iff.mpr (declared_only host s n m)⟩

end JsProof.Test262.BufferTarget
