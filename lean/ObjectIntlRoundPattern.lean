import ObjectIntlRoundGlyphs

/-!
The helper uses three non-digit captures separated by two digit runs.
This is a direct specialization of greedy character classes. An eligible
separator is nonempty, so the first successful match starts at index 0
and needs no backtracking. The proof derives all three captured texts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)
def span (p : Nat → Bool) : Text → Text × Text
  | [] => ([],[])
  | x::t =>
    if p x then
      let (h,r) := span p t
      (x::h,r)
    else ([],x::t)

def Stops (p : Nat → Bool) : Text → Prop
  | [] => True
  | x::_ => p x = false

theorem greedy {p : Nat → Bool} {ys xs : Text}
    (hit : ∀ x ∈ xs, p x = true) (stop : Stops p ys) : span p (xs ++ ys) = (xs,ys) := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change p y = false at stop
      rw [List.nil_append,span,stop]; rfl
  | cons x xs ih =>
    have head := hit _ (.head ..)
    have tail := ih (fun _ ok => hit _ (.tail _ ok))
    rw [List.cons_append,span,head,tail];rfl

def captures (a : Alphabet) (s : Text) : Option Affix :=
  let other := fun i => !a.known i
  let (left,s) := span other s
  let (whole,s) := span a.known s
  let (sep,s) := span other s
  let (frac,s) := span a.known s
  let (right,_) := span other s
  if whole = [] ∨ frac = [] then none else some ⟨left,sep,right⟩

theorem transliterated {a : Alphabet} {xs : Text} (all : DigitsOf xs) :
    ∀ c ∈ a.localize xs, a.known c = true := by
  induction xs with
  | nil => exact fun _ no => nomatch no
  | cons x xs ih =>
    intro d member
    cases member with
    | head => exact a.matches (all x (.head ..)).1 (all x (.head ..)).2
    | tail _ later => exact ih (fun _ h => all _ (.tail _ h)) _ later

theorem different {p : Nat → Bool} {xs rest : Text}
    (hit : ∀ x ∈ xs, p x = true) (nonempty : xs ≠ []) :
    Stops (fun k => !p k) (xs ++ rest) := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons x xs =>
    change (!p x) = false
    rw [hit x (.head ..)]
    rfl

theorem before {a : Alphabet} {xs rest : Text}
    (st : Static a xs) (nonempty : xs ≠ []) : Stops a.known (xs ++ rest) := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons _ _ => exact st _ (.head ..)

theorem terminal {a : Alphabet} {xs : Text} (st : Static a xs) : Stops a.known xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact st _ (.head ..)

theorem Static.map {a : Alphabet} {xs : Text} (st : Static a xs) :
    ∀ i ∈ xs, (!a.known i) = true := by
  intro i hi
  rw [st i hi]; rfl

theorem nonempty {a : Alphabet} {t : Text} (ne : t ≠ []) : a.localize t ≠ [] := by
  cases t with
  | nil => exact (ne rfl).elim
  | cons _ _ => exact fun h => nomatch h
theorem captured {a : Alphabet} {f : Affix} {b : Body}
    (ok : Eligible a f) (good : b.WellFormed) (sep : b.fraction ≠ []) :
    captures a (localized a f b) = some f := by
  have lhs := transliterated (a:=a) good.2.1
  have rhs := transliterated (a:=a) good.2.2
  have integer := nonempty (a:=a) good.1
  have digits := nonempty (a:=a) sep
  have empty : Stops (fun i => !a.known i) [] := True.intro
  have last := greedy ok.right.map empty
  rw [List.append_nil] at last
  unfold captures localized
  rw [ite_eq_right sep]
  dsimp only
  rw [greedy ok.left.map (different lhs integer)]
  dsimp only
  rw [greedy lhs (before ok.sep ok.nonempty)]
  dsimp only
  rw [greedy ok.sep.map (different rhs digits)]
  dsimp only
  rw [greedy rhs (terminal ok.right)]
  dsimp only
  rw [last]
  dsimp only
  exact ite_eq_right (fun bad => digits (bad.resolve_left integer))

end JsProof.Objects.Intl.Round
