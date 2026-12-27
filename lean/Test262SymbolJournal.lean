import Test262SymbolPool

/-! Journal indices identify new private symbols independently of
the starting registry. An intern request may allocate or hit an earlier
entry. Every replay preserves older identities and all old keys. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Symbols
open Objects
open Values (Text)

inductive Event where
  | create (description : Option Text)
  | intern (key : Text)
  deriving Repr, Lean.ToExpr

abbrev Journal := List Event

def Event.cell (step : Nat) : Event → Cell
  | .create d => .localId step d
  | .intern k => .registered k

def replay (prior : Pool) : Journal → Pool
  | [] => prior
  | e :: es => (reserve (e.cell es.length) (replay prior es)).2

def issued (x : Cell) : Journal → Bool
  | [] => false
  | e :: es => decide (x = e.cell es.length) || issued x es

inductive Issued (x : Cell) : Journal → Prop where
  | now : x = e.cell es.length → Issued x (e :: es)
  | prior : Issued x es → Issued x (e :: es)

theorem issued_iff : issued x hist = true ↔ Issued x hist := by
  constructor
  · intro ok
    induction hist with
    | nil => cases ok
    | cons e es ih =>
      rw [issued,Bool.or_eq_true,decide_eq_true_eq] at ok
      exact ok.elim Issued.now (fun earlier => .prior (ih earlier))
  · intro done
    induction done with
    | now same => rw [issued,Bool.or_eq_true,decide_eq_true_eq];exact Or.inl same
    | prior _ ih => rw [issued,ih];exact Bool.or_true _

theorem available (prior : Pool) (done : Issued x hist) :
    ∃ i, find x (replay prior hist) = some i := by
  induction done with
  | now same =>
    rw [same,replay]
    exact ⟨_,reserved _ _⟩
  | prior _ ih =>
    obtain ⟨_,hit⟩ := ih
    rw [replay];exact ⟨_,stable _ hit⟩

theorem extends_pool {prior : Pool} {id : SymbolId} (hist : Journal)
    (old : find x prior = some id) : find x (replay prior hist) = some id := by
  induction hist with
  | nil => exact old
  | cons e es ih => exact stable _ ih

theorem append_only (prior : Pool) (hist : Journal) : ∃ newer, replay prior hist = newer ++ prior := by
  induction hist with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨newer,same⟩ := ih
    rw [replay,reserve]
    split
    · exact ⟨newer,same⟩
    · exact ⟨_ :: newer,congrArg (List.cons _) same⟩

theorem preserved {prior : Pool} (hist : Journal) (valid : Unique prior) :
    Unique (replay prior hist) := by
  induction hist with
  | nil => exact valid
  | cons e es ih => exact reserve_unique ih _

theorem private_free {prior : Pool} (earlier : Earlier prior) (hist : Journal)
    (d : Option Text) (bound : hist.length ≤ n) :
    find (.localId n d) (replay prior hist) = none := by
  induction hist with
  | nil => exact earlier.2 _ _
  | cons e es ih =>
    have different : Cell.localId n d ≠ e.cell es.length := by
      intro equal
      cases e with
      | intern => cases equal
      | create =>
        have bad := (Cell.localId.inj equal).1
        rw [bad] at bound
        exact Nat.not_succ_le_self _ bound
    have old := ih (Nat.le_trans (Nat.le_succ _) bound)
    rw [replay,reserve]
    split
    · exact old
    · exact (ite_eq_right different).trans old

theorem creates {prior : Pool} (earlier : Earlier prior) (hist : Journal) (d : Option Text) :
    replay prior (.create d :: hist) =
      .localId hist.length d :: replay prior hist := by
  rw [replay,Event.cell,reserve,private_free earlier hist d (Nat.le_refl _)]

theorem creates_fresh {prior : Pool} (earlier : Earlier prior) (hist : Journal) (d : Option Text) :
    find (.localId hist.length d) (replay prior (.create d :: hist)) =
      some (next (replay prior hist)) ∧
    ∀ x i, find x (replay prior hist) = some i → i ≠ next (replay prior hist) := by
  rw [creates earlier,find,ite_eq_left rfl]
  exact ⟨rfl,fun _ _ h => Nat.ne_of_lt (limits h).2⟩

theorem existing {prior : Pool} {hist : Journal} {key : Text} {id : SymbolId}
    (hit : find (.registered key) (replay prior hist) = some id) :
    replay prior (.intern key :: hist) = replay prior hist := by
  rw [replay,Event.cell,reserve,hit]

theorem absent {prior : Pool} {hist : Journal} {key : Text}
    (miss : find (.registered key) (replay prior hist) = none) :
    replay prior (.intern key :: hist) = .registered key :: replay prior hist := by
  rw [replay,Event.cell,reserve,miss]

end JsProof.Test262.Symbols
