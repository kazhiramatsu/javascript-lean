import ObjectRegExpFlags

/-! Each successful flags lookup has a unique full derivation. In the
pristine RegExp case the canonical spelling has exactly the membership
of [[OriginalFlags]], independent of the order of the literal letters. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.RegExpFlags
open Values (Text)

variable {S : Type} {call : Calls S} {h : Heap S}

theorem collect_iff :
    collect call i fuel fs h = some out ↔ Steps call i fuel fs h out := by
  constructor
  · intro hit
    induction fs generalizing out h with
    | nil => cases hit; exact .done
    | cons f fs ih =>
      rw [collect] at hit
      cases eq : get call h i f.key (.object i) fuel with
      | none => rw [eq] at hit; cases hit
      | some first =>
        obtain ⟨c,t⟩ := first
        rw [eq] at hit
        cases c with
        | typeError => cases hit; exact .error (get_iff.mpr eq)
        | throwValue => cases hit; exact .raised (get_iff.mpr eq)
        | normal v =>
          change (collect call i fuel fs t).map _ = _ at hit
          cases rest : collect call i fuel fs t with
          | none => rw [rest] at hit; cases hit
          | some result =>
            rw [rest] at hit
            cases hit
            exact .next (get_iff.mpr eq) (ih rest)
  · intro ran
    induction ran with
    | done => rfl
    | error step | raised step => rw [collect,get_iff.mp step]; rfl
    | next step _ ih =>
      rw [collect,get_iff.mp step]
      change (collect _ _ _ _ _).map _ = _
      rw [ih]
      rfl

theorem run_iff : run call fuel h v = some out ↔ Executed call fuel h v out := by
  constructor
  · intro hit
    cases v with
    | primitive => cases hit; exact .primitive
    | symbol => cases hit; exact .symbol
    | object i =>
      rw [run] at hit
      cases eq : collect call i fuel order h with
      | none => rw [eq] at hit; cases hit
      | some fields =>
        rw [eq] at hit
        cases hit
        exact .object (collect_iff.mp eq)
  · intro ran
    cases ran with
    | primitive | symbol => rfl
    | object fields => rw [run,collect_iff.mpr fields]; rfl

theorem Executed.unique (a : Executed call fuel h v x) (b : Executed call fuel h v y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def canonical (codes : Text) : List Flag → Text
  | [] => []
  | f :: fs => prepend f (codes.contains f.unit) (canonical codes fs)

theorem pristine {codes : Text}
    (read : ∀ f : Flag, Get call h i f.key (.object i) fuel
      (.normal (.primitive (.flag (codes.contains f.unit))),h)) (fs : List Flag) :
    Steps call i fuel fs h (.normal (canonical codes fs),h) := by
  induction fs with
  | nil => exact .done
  | cons f fs ih => exact .next (read f) ih

theorem canonical_read {codes : Text}
    (read : ∀ f : Flag, Get call h i f.key (.object i) fuel
      (.normal (.primitive (.flag (codes.contains f.unit))),h)) :
    run call fuel h (.object i) = some (.normal (.primitive (.text (canonical codes order))),h) :=
  run_iff.mpr (.object (pristine read order))

theorem covers (f : Flag) : f ∈ order := by cases f <;> decide

theorem lacks (codes : Text) (q : Nat) (fs : List Flag) (empty : codes.contains q = false) :
    (canonical codes fs).contains q = false := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [canonical,prepend]
    split
    next yes =>
      have ne : (q == f.unit) = false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        rw [Nat.eq_of_beq_eq_true eq,yes] at empty
        cases empty
      rw [List.contains_cons,ne,ih]
      rfl
    next => exact ih

theorem retains (codes : Text) (q : Flag) (fs : List Flag)
    (present : codes.contains q.unit = true) (member : q ∈ fs) :
    (canonical codes fs).contains q.unit = true := by
  induction fs with
  | nil => cases member
  | cons f fs ih =>
    rw [canonical,prepend]
    rcases List.mem_cons.mp member with eq | tail
    · subst f
      have eq : (q.unit == q.unit) = true := Nat.beq_refl _
      rw [present,ite_eq_left rfl,List.contains_cons,eq]
      rfl
    · split
      next => rw [List.contains_cons,ih tail,Bool.or_true]
      next => exact ih tail

theorem canonical_contains (codes : Text) (q : Flag) :
    (canonical codes order).contains q.unit = codes.contains q.unit := by
  cases ok : codes.contains q.unit with
  | false => exact lacks codes _ order ok
  | true => exact retains codes _ order ok (covers q)

theorem global (codes : Text) :
    (canonical codes order).contains 103 = codes.contains 103 :=
  canonical_contains codes .global

end JsProof.Objects.RegExpFlags
