import FlowClassLinearScope
import ObjectStringSplitSticky

/-! Stop at the requested field count, including zero. A successful cut
    resumes at the end of its match. Splitting at the empty string
    advances by UTF-16 code units rather than code points. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SplitFields
open Objects.Strings
open Values (Text)
open Linear (effect sequence machine Code)
variable {S : Type}

def units : Text → Nat → Code S (List Text)
  | [],_ | _,0 => .done []
  | c :: cs,n+1 => .read fun _ =>
    (units cs n).bind fun rest => .done ([c] :: rest)

theorem units_effect (s : Text) (n) (h : S) :
    effect (units s n) h = some (Sticky.units s n,h) := by
  induction s generalizing n with
  | nil => cases n <;> rfl
  | cons c cs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [units,effect,sequence,ih]
      rfl

def cut (s q : Text) (i : Nat) : Nat → Code S (List Text)
  | 0 => .done []
  | n+1 => .read fun _ =>
    match Occurrence.first s q i with
    | none => .done [s.drop i]
    | some j => (cut s q (j+q.length) n).bind fun rest =>
      .done (Replacement.gap s i j :: rest)

theorem cuts (s q : Text) (i n) (h : S) :
    ∃ out, effect (cut s q i n) h = some (out,h) ∧ Splitting.Cuts s q i n out := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,.full⟩
  | succ n ih =>
    rw [cut,effect]
    cases found : Occurrence.first s q i with
    | none => exact ⟨_,rfl,.done (Replacement.first_none.mp found)⟩
    | some j =>
      obtain ⟨rest,eq,tail⟩ := ih (j+q.length)
      rw [sequence,eq]
      exact ⟨_,rfl,.step (Replacement.first_iff.mp found) tail⟩

def plain (s : Text) (sep : Option Text) (n : Nat) : Code S (List Text) :=
  match sep with
  | none => .done ([s].take n)
  | some [] => units s n
  | some q => cut s q 0 n

theorem plain_effect (s sep n) (h : S) :
    effect (plain s sep n) h = some (Splitting.split s sep n,h) := by
  rcases sep with _|(_|⟨c,cs⟩)
  · rfl
  · exact units_effect s n h
  obtain ⟨out,eq,hit⟩ := cuts s (c::cs) 0 n h
  have same := Splitting.split_iff.mpr (Splitting.Split.fields
    (fun no => by cases no) hit)
  rw [same]
  exact eq

end JsProof.Flow.SplitFields
