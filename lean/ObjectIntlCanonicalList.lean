import ObjectIntlCanonicalTag

/-!
The priority list keeps the first occurrence of each canonicalized
locale. Canonically equal spellings do not move an earlier entry.
The resulting list has no duplicates and extends the initial prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
abbrev Tags := List Text

def add (seen : Tags) (name : Text) :=
  if admitted name seen then seen else seen ++ [name]

theorem admits_iff {name xs} : admitted name xs = true ↔ name ∈ xs := by
  refine ⟨admits,?_⟩
  intro mem
  induction mem with
  | head =>
    change (decide (_ = _) || _) = true
    rw [decide_eq_true rfl]; rfl
  | tail _ _ ih =>
    change (_ || admitted _ _) = true
    rw [ih,Bool.or_true]

def collect (seen : Tags) : Tags → Option Tags
  | [] => some seen
  | tag::raw => do
    let name ← canonical tag
    collect (add seen name) raw

inductive Selected : Tags → Tags → Tags → Prop where
  | done : Selected seen [] seen
  | duplicate : Admitted tag name → name ∈ seen →
      Selected seen raw result → Selected seen (tag::raw) result
  | insert : Admitted tag name → name ∉ seen →
      Selected (seen ++ [name]) raw result → Selected seen (tag::raw) result

theorem selected {seen raw result} (ok : collect seen raw = some result) :
    Selected seen raw result := by
  induction raw generalizing seen with
  | nil => cases ok; exact .done
  | cons tag tail ih =>
    rw [collect] at ok
    cases step : canonical tag with
    | none => rw [step] at ok; cases ok
    | some name =>
      rw [step] at ok
      have next : collect (add seen name) tail = some result := ok
      rw [add] at next
      split at next
      · next h => exact .duplicate (accepted step) (admits h) (ih next)
      · next h => exact .insert (accepted step) (fun mem => h (admits_iff.mpr mem)) (ih next)

theorem Selected.prefix {seen raw result} (steps : Selected seen raw result) :
    ∃ more, result = seen ++ more := by
  induction steps with
  | done => exact ⟨[],(List.append_nil _).symm⟩
  | duplicate _ _ _ ih => exact ih
  | insert _ _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [List.append_assoc] at eq
    exact ⟨_,eq⟩

theorem extend {seen : Tags} {name : Text} (distinct : seen.Nodup) (fresh : name ∉ seen) :
    (seen ++ [name]).Nodup := by
  induction seen with
  | nil => exact .cons (fun _ mem => by cases mem) .nil
  | cons x xs ih =>
    have prev := List.nodup_cons.mp distinct
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,ih prev.2 (fun mem => fresh (.tail _ mem))⟩
    intro mem
    rcases List.mem_append.mp mem with old|new
    · exact prev.1 old
    · cases new with
      | head => exact fresh (.head _)
      | tail _ impossible => cases impossible

theorem Selected.nodup {seen raw result} (steps : Selected seen raw result)
    (start : seen.Nodup) : result.Nodup := by
  induction steps with
  | done => exact start
  | duplicate _ _ _ ih => exact ih start
  | insert _ fresh _ ih => exact ih (extend start fresh)

theorem Selected.contents {seen raw result} (steps : Selected seen raw result) (name : Text) :
    name ∈ result ↔ name ∈ seen ∨ ∃ tag ∈ raw, Admitted tag name := by
  induction steps with
  | done =>
    refine ⟨Or.inl,?_⟩
    rintro (mem|⟨_,bad,_⟩)
    · exact mem
    · cases bad
  | @duplicate tag canon seen raw result ok old _ ih =>
    rw [ih]
    constructor
    · rintro (mem|⟨t,inTail,h⟩)
      · exact Or.inl mem
      · exact Or.inr ⟨t,.tail _ inTail,h⟩
    · rintro (mem|⟨t,all,h⟩)
      · exact Or.inl mem
      · cases all with
        | head =>
          have eq := h.spelling.trans ok.spelling.symm
          exact Or.inl (eq.symm ▸ old)
        | tail _ pos => exact Or.inr ⟨_,pos,h⟩
  | @insert tag canon seen raw result ok _ _ ih =>
    rw [ih]
    constructor
    · rintro (mem|⟨t,inTail,h⟩)
      · rcases List.mem_append.mp mem with prev|one
        · exact Or.inl prev
        · cases one with
          | head => exact Or.inr ⟨_,.head _,ok⟩
          | tail _ impossible => cases impossible
      · exact Or.inr ⟨t,.tail _ inTail,h⟩
    · rintro (mem|⟨t,all,h⟩)
      · exact Or.inl (List.mem_append.mpr (Or.inl mem))
      · cases all with
        | head =>
          have eq := h.spelling.trans ok.spelling.symm
          exact Or.inl (List.mem_append.mpr (Or.inr (eq.symm ▸ (.head [] : canon ∈ [canon]))))
        | tail _ pos => exact Or.inr ⟨_,pos,h⟩

end JsProof.Objects.Intl.Canonical
