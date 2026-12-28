import Init

/-!
A fragment reader consumes a complete local production, including its
terminator. At each boundary the next production starts on a new line.
Clients supply only readers that finish at a safe lexical boundary.
The tree relates the entire input to the ordered list of productions.
Separate literal equalities keep kernel reductions local to one edge.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFragments

def start (initial : Bool) (s : String) := if initial then s else "\n" ++ s

def concat (a b : String) := a ++ b

variable {α : Type}

inductive Spells (read : String → Option α) : Bool → List α → String → Prop
  | atom (initial : Bool) (s : String) (x : α) :
      read s = some x → Spells read initial [x] (start initial s)
  | pair : Spells read initial xs a → Spells read false ys b →
      Spells read initial (xs ++ ys) (concat a b)

structure Chunk (read : String → Option α) (initial : Bool) (s : String) where
  items : List α
  source : Spells read initial items s

def single (read : String → Option α) (initial : Bool) (s raw : String)
    (x : α) (ok : read raw = some x) (edge : start initial raw = s) : Chunk read initial s :=
  ⟨[x],by rw [← edge];exact .atom initial raw x ok⟩

def pair (read : String → Option α) (initial : Bool) (a b s : String)
    (l : Chunk read initial a) (r : Chunk read false b)
    (ok : concat a b = s) : Chunk read initial s :=
  ⟨l.items ++ r.items,by rw [← ok];exact .pair l.source r.source⟩

variable {read : String → Option α} {b : Bool} {s : String} {xs : List α}

theorem Spells.nonempty (h : Spells read b xs s) : xs ≠ [] := by
  induction h with
  | atom => intro eq;cases eq
  | pair _ _ ih _ => exact List.append_ne_nil_of_left_ne_nil ih _

theorem Spells.checked (h : Spells read b xs s) : ∀ x ∈ xs, ∃ raw, read raw = some x := by
  induction h with
  | atom _ raw x ok =>
    intro y h
    cases h with
    | head => exact ⟨_,ok⟩
    | tail _ t => cases t
  | pair _ _ left right =>
    intro x h
    cases List.mem_append.mp h with
    | inl l => exact left x l
    | inr r => exact right x r

end JsProof.Test262.IteratorFragments
