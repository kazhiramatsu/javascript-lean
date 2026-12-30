import ObjectIntlDisplayVariantsColumn

/-!
Produce the calls in nested loop order. Each entry holds the actual filtered-and-joined code and the label used by the diagnostic string. An empty row is filtered out. Compute call counts once per column.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)

structure Tables where
  languages : Table
  scripts : Table
  regions : Table
  entries : Table
  deriving Repr, Lean.ToExpr

structure Row where
  l : Entry
  s : Entry
  r : Entry
  path : Table

def compact : List Text → List Text
  | [] => []
  | w::ws => put w (compact ws)

def join (sep : Text) : List Text → Text
  | [] => []
  | w::ws => w ++ ws.flatMap (sep ++ ·)

def message (x : Row) :=
  let names := compact ([x.l.label,x.s.label,x.r.label] ++ x.path.map Entry.label)
  join [44,32] names ++ [58,32] ++ tag x.l.word x.s.word x.r.word (x.path.map Entry.word)

def Row.code (x : Row) := tag x.l.word x.s.word x.r.word (x.path.map Entry.word)

theorem joined (l : Text) (ws : List Text) : join [45] (l::ws) = encode l ws := by
  have yes : ws.flatMap ([45] ++ ·) = Canonical.suffix ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,Canonical.suffix,ih]
      rfl
  rw [join,yes]
  rfl

theorem begins {l : Entry} (s r : Entry) (v : Cell) (nonempty : l.word ≠ []) :
    join [45] (compact [l.word,s.word,r.word,v.1.word]) =
      Row.code ⟨l,s,r,initial v⟩ := by
  rw [compact,put,ite_eq_right nonempty,joined,compact,compact,compact,compact]
  change encode l.word (tail s.word r.word (put v.1.word [])) =
    encode l.word (tail s.word r.word ((initial v).map Entry.word))
  have eq : put v.1.word [] = (initial v).map Entry.word := by
    unfold put initial
    split <;> rfl
  rw [eq]

theorem advanced (l s r v : Entry) (vs : Table) :
    Row.code ⟨l,s,r,vs ++ [v]⟩ = Row.code ⟨l,s,r,vs⟩ ++ 45::v.word := by
  change tag _ _ _ ((vs ++ [v]).map Entry.word) = tag _ _ _ (vs.map Entry.word) ++ 45::v.word
  rw [List.map_append,List.map_cons,List.map_nil,continued]

def columns (xs : Table) := (number 0 xs).flatMap (paths xs)

def rows (p : Tables) : List Row := p.languages.flatMap fun l =>
  p.scripts.flatMap fun s => p.regions.flatMap fun r =>
    (columns p.entries).map fun vs => ⟨l,s,r,vs⟩

def cost (xs : Table) : List Cell → Nat
  | [] => 0
  | v::vs => (extra xs v).length+1 + cost xs vs

def calls (p : Tables) := p.languages.length * (p.scripts.length *
  (p.regions.length * cost p.entries (number 0 p.entries)))

theorem count (xs : Table) (cells : List Cell) :
    (cells.flatMap (paths xs)).length = cost xs cells := by
  induction cells with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons,List.length_append,paths,length_trail,ih,cost]

theorem times {α β : Type} (xs : List α) {f : α → List β} {n : Nat}
    (same : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul];rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,same,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem counted (p : Tables) : (rows p).length = calls p := by
  apply times p.languages
  intro l
  apply times p.scripts
  intro s
  apply times p.regions
  intro r
  rw [List.length_map]
  exact count ..

end JsProof.Objects.Intl.DisplayVariants
