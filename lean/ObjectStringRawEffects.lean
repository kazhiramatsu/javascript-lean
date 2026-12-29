import ObjectStringRaw

/-! Local stopping behavior, snapshot order, and irrelevance of
extra, already evaluated substitutions. The latter allows extra
objects with arbitrary conversion side effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.StringRaw
open Values (Text)
open Compound (chain)
variable {S : Type} {ops : Ops S} {h t b c : Heap S} {template raw e x : Value}
  {p : Plan} {args : List Value} {source k remaining fuel : Nat} {a s : Text}

theorem Prepared.snapshot (ok : Prepared ops h template (.normal p,t)) :
    ∃ obj u raw v w,
      ArraySearch.toObject ops.base h template = some (.normal obj,u) ∧
      ops.base.get u obj rawKey = some (.normal raw,v) ∧
      ArraySearch.toObject ops.base v raw = some (.normal p.source,w) ∧
      ArrayJoin.measure ops w p.source = some (.normal p.count,t) := by
  cases ok with
  | normal first rest =>
    cases rest with
    | normal second rest =>
      cases rest with
      | normal third rest =>
        cases rest with
        | normal last eq => cases eq; exact ⟨_,_,_,_,_,first,second,third,last⟩

theorem nullish (ops : Ops S) (h : Heap S) (args : List Value) (fuel : Nat) :
    invoke ops h .undef args fuel = some (.typeError,h) ∧
    invoke ops h (.primitive .null) args fuel = some (.typeError,h) := ⟨rfl,rfl⟩

theorem raw_throws (ok : ops.base.get h source rawKey = some (.throwValue e,t)) :
    invoke ops h (.object source) args fuel = some (.throwValue e,t) := by
  rw [invoke,prepare]
  dsimp only [ArraySearch.toObject,chain,Option.bind,Outcome.bind]
  rw [ok]

theorem length_throws (got : ops.base.get h source rawKey = some (.normal (.object k),b))
    (bad : ops.base.get b k Assign.lengthKey = some (.throwValue e,t)) :
    invoke ops h (.object source) args fuel = some (.throwValue e,t) := by
  rw [invoke,prepare]
  dsimp only [ArraySearch.toObject,chain,Option.bind,Outcome.bind]
  rw [got]
  dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind,ArrayJoin.measure]
  rw [bad]

theorem empty (ok : Prepared ops h template (.normal ⟨source,0⟩,t)) :
    invoke ops h template args fuel = some (.normal [],t) := by
  rw [invoke, prepare_iff.mpr ok]
  exact scan_iff.mpr ⟨0,.done,Nat.zero_le _⟩

theorem key_throws (bad : ops.base.get h source (Assign.indexKey k) = some (.throwValue e,t)) :
    advance ops h source k remaining args a = some (.throwValue e,t) := by
  rw [advance,piece,bad];rfl

theorem literal_throws (got : ops.base.get h source (Assign.indexKey k) = some (.normal x,b))
    (bad : ops.text b x = some (.throwValue e,t)) :
    advance ops h source k remaining args a = some (.throwValue e,t) := by
  rw [advance,piece,got]
  dsimp only [chain,Option.bind,Outcome.bind,addText]
  rw [bad]

theorem last (got : piece ops h source k a = some (.normal s,t)) :
    advance ops h source k 0 args a = some (.normal s,t) := by
  rw [advance,got];rfl

theorem gap (got : piece ops h source k a = some (.normal s,t)) :
    advance ops h source k remaining [] a = some (.normal s,t) := by
  rw [advance,got];cases remaining <;> rfl

theorem substitution_throws (got : piece ops h source k a = some (.normal s,b))
    (bad : ops.text b x = some (.throwValue e,t)) :
    advance ops h source k (remaining+1) (x::args) a = some (.throwValue e,t) := by
  rw [advance,got]
  dsimp only [chain,Option.bind,Outcome.bind,substitution,addText]
  rw [bad]

theorem advance_extra (room : remaining ≤ args.length) (more : List Value) :
    advance ops h source k remaining (args ++ more) a =
      advance ops h source k remaining args a := by
  cases remaining with
  | zero => rfl
  | succ =>
    cases args with
    | nil => cases room
    | cons => rfl

theorem scan_extra (room : remaining ≤ args.length + 1) (more : List Value) :
    scan ops source h k (args ++ more) a remaining fuel =
      scan ops source h k args a remaining fuel := by
  induction remaining generalizing h k args a fuel with
  | zero => rw [scan,scan]
  | succ n ih =>
    cases fuel with
    | zero => rw [scan,scan]
    | succ budget =>
      have enough := Nat.le_of_succ_le_succ room
      rw [scan,scan,advance_extra enough more]
      cases hit : advance ops h source k n args a with
      | none => rfl
      | some pair =>
        obtain ⟨result,u⟩ := pair
        cases result with
        | typeError | throwValue => rfl
        | normal v =>
          dsimp only [chain,Option.bind,Outcome.bind]
          cases args with
          | nil =>
            have zero := Nat.eq_zero_of_le_zero enough
            subst n
            rw [scan,scan]
          | cons x xs => exact ih enough

theorem ignore_extra (ok : Prepared ops h template (.normal p,t))
    (room : p.count ≤ args.length + 1) (more : List Value) :
    invoke ops h template (args ++ more) fuel = invoke ops h template args fuel := by
  rw [invoke,invoke,prepare_iff.mpr ok]
  exact scan_extra room more

end JsProof.Objects.StringRaw
