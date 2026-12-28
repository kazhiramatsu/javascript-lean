import ObjectRegExpSetOperation

/-! All members consume one fixed number of code points. A successful
attempt has the source positions prescribed by that width and calls
the supplied continuation once. Paired start and end assertions bound
the complete string when present. There is no global or sticky flag. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSetFold
open Values (Text Number)
open RegExpCore (Matcher Cursor Before Forward Code Hit)
open RegExpContext (walk Tried walk_iff)

def Rule.permit (p : Rule) (x : Cursor) : Bool :=
  p.valid && decide (p.expr.width ≤ x.rest.length) &&
    decide (p.anchored = true → x.index = 0 ∧ p.expr.width = x.rest.length) &&
    admits (x.rest.take p.expr.width) && p.accepts (x.rest.take p.expr.width)

def Permitted (p : Rule) (x : Cursor) :=
  p.valid = true ∧ p.expr.width ≤ x.rest.length ∧
    (p.anchored = true → x.index = 0 ∧ p.expr.width = x.rest.length) ∧
    admits (x.rest.take p.expr.width) = true ∧ p.Member (x.rest.take p.expr.width)

theorem permit_iff {p : Rule} {x : Cursor} : p.permit x = true ↔ Permitted p x := by
  simp only [Rule.permit,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,b,c,d,(Rule.meaning d).mp e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,(Rule.meaning d).mpr e⟩

def consume (p : Rule) (x : Cursor) :=
  {x with index := x.index + p.expr.width,rest := x.rest.drop p.expr.width}

def compile (p : Rule) : Matcher := fun x k => if p.permit x then k (consume p x) else none

theorem attempt : compile p x some = some y ↔ Permitted p x ∧ y = consume p x := by
  rw [compile]
  split
  next yes =>
    exact ⟨fun eq => ⟨permit_iff.mp yes,(Option.some.inj eq).symm⟩,fun h => congrArg some h.2.symm⟩
  next no =>
    exact ⟨fun eq => (by cases eq),fun h => False.elim (no (permit_iff.mpr h.1))⟩

theorem moves {p : Rule} {x : Cursor} (ok : p.permit x = true) :
    Before x (consume p x) ∧ x.index < (consume p x).index := by
  obtain ⟨good,room,_⟩ := permit_iff.mp ok
  have active := (of_decide_eq_true (Bool.and_eq_true_iff.mp good).2).1
  refine ⟨⟨x.rest.take p.expr.width,(List.take_append_drop ..).symm,?_⟩,
    Nat.lt_add_of_pos_right active⟩
  rw [List.length_take,Nat.min_eq_left room]
  rfl

theorem compiled (p : Rule) : Forward (compile p) := by
  constructor
  · intro x k z ok
    rw [compile] at ok
    split at ok
    next yes => exact ⟨_,(moves yes).1,ok⟩
    next => cases ok
  · intro x k t same
    rw [compile,compile]
    split
    next yes => exact same _ (moves yes).1
    next => rfl

def Rule.header (_p : Rule) : Code := ⟨.empty,0,false,false,false⟩

def Rule.search (p : Rule) (s : Text) (v : Number) :=
  walk (compile p) false (p.header.start v) s

def Rule.Selected (p : Rule) (s : Text) (v : Number) (r : Option Hit) :=
  Tried (compile p) false (p.header.start v) s r

theorem nonstateful (p : Rule) (v : Number) : p.header.start v = 0 := rfl

variable {p : Rule} {s : Text} {r : Option Hit}

theorem search_iff : p.search s v = r ↔ p.Selected s v r := walk_iff

theorem bounded {r : Hit} (ok : p.Selected s v (some r)) :
    r.start.index ≤ r.stop.index ∧ r.stop.index ≤ s.length := by
  obtain ⟨_,progress,total⟩ := ok.bounds (compiled p)
  rw [nonstateful,Nat.zero_add] at total
  exact ⟨progress.bounded.1,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)⟩

end JsProof.Objects.RegExpSetFold
