import ObjectStringRawEffects

/-! A successful prefix of String.raw with no substitutions, followed
by a firing indexed getter. Count each prior read and string conversion
and retain its post-state. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.StringRaw
open Values (Text)
variable {S : Type}

def preceding (ops : Ops S) (source : ObjectId) (h : Heap S) (k : Nat) (a : Text) :
    Nat → Option (Heap S)
  | 0 => some h
  | n+1 => do
    let (.normal b,t) ← piece ops h source k a | none
    preceding ops source t (k+1) b n

inductive Preceding (ops : Ops S) (source : ObjectId) :
    Heap S → Nat → Text → Nat → Heap S → Prop where
  | done : Preceding ops source h k a 0 h
  | more : Piece ops h source k a (.normal b,t) →
      Preceding ops source t (k+1) b n u → Preceding ops source h k a (n+1) u

variable {ops : Ops S} {source : ObjectId} {h t u : Heap S}
  {k n remaining fuel : Nat} {a : Text} {e : Value}

theorem preceding_iff : preceding ops source h k a n = some u ↔ Preceding ops source h k a n u := by
  constructor
  · induction n generalizing h k a with
    | zero => intro eq; cases eq; exact .done
    | succ n ih =>
      intro ok
      obtain ⟨⟨c,b⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | normal => exact .more (piece_iff.mp head) (ih rest)
      | _ => cases rest
  · intro ok
    induction ok with
    | done => rfl
    | more head _ ih => rw [preceding,piece_iff.mpr head]; exact ih

theorem Preceding.thrown (seen : Preceding ops source h k a n u)
    (bad : ops.base.get u source (Assign.indexKey (k+n)) = some (.throwValue e,t))
    (existsNext : n < remaining) :
    Visits ops source h k [] a remaining (.throwValue e,t) (n+1) := by
  induction seen generalizing remaining with
  | done =>
    cases remaining with
    | zero => cases existsNext
    | succ => exact .thrown (advance_iff.mp (key_throws bad))
  | @more h k a b w n u head _ ih =>
    cases remaining with
    | zero => cases existsNext
    | succ m =>
      have index : k + 1 + n = k + (n + 1) := by
        rw [Nat.add_assoc,Nat.add_comm 1 n]
      rw [← index] at bad
      exact .more (advance_iff.mp (gap (piece_iff.mpr head)))
        (ih bad (Nat.lt_of_succ_lt_succ existsNext))

theorem next_throws (prepared : Prepared ops h (.object i) (.normal ⟨source,remaining⟩,b))
    (seen : Preceding ops source b 0 [] n u)
    (bad : ops.base.get u source (Assign.indexKey n) = some (.throwValue e,t))
    (inside : n < remaining) (room : n < fuel) :
    invoke ops h (.object i) [] fuel = some (.throwValue e,t) := by
  refine invoke_iff.mpr ⟨n+1,.ready prepared (seen.thrown ?_ inside),room⟩
  rw [Nat.zero_add]
  exact bad

end JsProof.Objects.StringRaw
