import ObjectIntlDisplayVariantsGrammar

/-!
The secondary loop appends each nonempty subtag at an index different from the primary one. Keep the entire prefix so the next call sees every previous append. A single check of the full column proves validity of all its prefixes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)
open DisplayCode (variants)

structure Entry where
  word : Text
  label : Text
  deriving Repr, Lean.ToExpr

abbrev Table := List Entry
abbrev Cell := Entry × Nat
def number : Nat → Table → List Cell
  | _,[] => []
  | n,w::ws => (w,n)::number (n+1) ws

def initial (v : Cell) : Table := if v.1.word = [] then [] else [v.1]
def wanted (v w : Cell) := !w.1.word.isEmpty && decide (w.2 ≠ v.2)
def extra (vs : Table) (v : Cell) : Table :=
  if v.1.word = [] then [] else ((number 0 vs).filter (wanted v)).map Prod.fst

def trail (taken : Table) : Table → List Table
  | [] => [taken]
  | w::ws => taken :: trail (taken ++ [w]) ws

def paths (vs : Table) (v : Cell) := trail (initial v) (extra vs v)
def final (vs : Table) (v : Cell) := (initial v ++ extra vs v).map Entry.word

def check (vs : Table) (v : Cell) :=
  let last := final vs v
  last.all remaining && variants [] last && decide (last.length ≤ 10)

theorem full {vs v} (yes : check vs v = true) : Ready (final vs v) := by
  change ((final vs v).all remaining && variants [] (final vs v) &&
    decide ((final vs v).length ≤ 10)) = true at yes
  rw [Bool.and_eq_true,Bool.and_eq_true,Values.checked_all,decide_eq_true_eq] at yes
  exact ⟨yes.1.1,yes.1.2,yes.2⟩

theorem cut {seen xs ys} (yes : variants seen (xs ++ ys) = true) :
    variants seen xs = true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,variants,Bool.and_eq_true] at yes
    rw [variants,Bool.and_eq_true]
    exact ⟨yes.1,ih yes.2⟩

theorem Ready.left {xs ys} (ok : Ready (xs ++ ys)) : Ready xs := by
  have short := ok.short
  rw [List.length_append] at short
  refine ⟨?_,cut ok.distinct,Nat.le_trans (Nat.le_add_right _ _) short⟩
  exact fun w mem => ok.every w (List.mem_append.mpr (.inl mem))

theorem active {xs ys : Table} (ok : Ready ((xs ++ ys).map Entry.word)) :
    ∀ ws ∈ trail xs ys, Ready (ws.map Entry.word) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil] at ok
    intro ws mem
    rw [List.mem_singleton.mp mem]
    exact ok
  | cons y ys ih =>
    intro ws mem
    rw [trail,List.mem_cons] at mem
    rcases mem with rfl|later
    · rw [List.map_append] at ok
      exact ok.left
    · apply ih _ ws later
      rw [List.append_assoc]
      exact ok

theorem tested {vs v} (yes : check vs v = true) :
    ∀ ws ∈ paths vs v, Ready (ws.map Entry.word) := active (full yes)

theorem length_trail (xs ys : Table) :
    (trail xs ys).length = ys.length+1 := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih => rw [trail,List.length_cons,ih,List.length_cons]

theorem emptyOnly {vs v} (none : v.1.word = []) : paths vs v = [[]] := by
  rw [paths,initial,extra,ite_eq_left none,ite_eq_left none]; rfl

end JsProof.Objects.Intl.DisplayVariants
