import Test262StringCasePlaneHex
import Test262StringCasePlaneMachine

/-! A generative grammar for the dense literal. Comments are the only
free text. The kernel restricts each to a closed ASCII block without
internal stars. Row count and row order depend on the semantic list,
never on the amount or content of annotation text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePlane
open Objects
open Values (Text Number)
open Strings.Casing (Direction)


abbrev Note := List Char

def allowed (cs : Note) : Bool :=
  cs.all (fun c => decide (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '*'))

def annotate (cs : Note) : String :=
  if cs.isEmpty || !allowed cs then ""
  else " /* " ++ String.ofList cs ++ " */"

def Annotation (s : String) : Prop :=
  s = "" ∨ ∃ note, allowed note = true ∧ s = " /* " ++ String.ofList note ++ " */"

theorem legal (cs : Note) : Annotation (annotate cs) := by
  cases ok : allowed cs with
  | false => exact Or.inl (by rw [annotate,ok,Bool.not_false,Bool.or_true];rfl)
  | true =>
    rw [annotate,ok]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨cs,ok,rfl⟩

def fields (up down note : String) : String :=
  "  [" ++ up ++ ", " ++ down ++ "]," ++ note ++ "\n"

def line (p : Pair) (cs : Note) := fields (quoted p.upper) (quoted p.lower) (annotate cs)

def Literal (p : Pair) (s : String) : Prop :=
  ∃ a b note, Quoted a p.upper ∧ Quoted b p.lower ∧ Annotation note ∧ s = fields a b note

inductive Dense : List String → List Pair → Prop
  | nil : Dense [] []
  | cons : Literal p s → Dense tail ps → Dense (s :: tail) (p :: ps)

def WellFormed (ps : List Pair) : Prop :=
  ∀ i p, atIndex ps i = some p → Text.Valid p.upper ∧ Text.Valid p.lower

theorem valid {n : Nat} (small : n ≤ 65536) : WellFormed (rows n) := by
  intro i p found
  have inside {xs : List Pair} {k : Nat} (atK : atIndex xs k = some p) : k < xs.length := by
    induction xs generalizing k with
    | nil => cases atK
    | cons x xs ih =>
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ k => exact Nat.succ_lt_succ (ih atK)
  have lt := inside found
  rw [total] at lt
  rw [item lt] at found
  cases Option.some.inj found
  have fits := Nat.lt_of_lt_of_le lt small
  exact ⟨(direct .upper fits).2.2.1,(direct .lower fits).2.2.1⟩

theorem dense {ps : List Pair} {notes : List Note}
    (wf : WellFormed ps) (room : ps.length ≤ notes.length) :
    Dense (List.zipWith line ps notes) ps := by
  induction ps generalizing notes with
  | nil => rw [List.zipWith_nil_left]; exact .nil
  | cons p ps ih =>
    obtain ⟨up,down⟩ := wf 0 p rfl
    cases notes with
    | nil => exact False.elim (Nat.not_succ_le_zero _ room)
    | cons n ns =>
      rw [List.zipWith_cons_cons]
      exact .cons ⟨_,_,_,literal up,literal down,legal n,rfl⟩
        (ih (fun i q h => wf (i+1) q h) (Nat.le_of_succ_le_succ room))

def lines (ps : List Pair) (notes : List Note) :=
  List.zipWith line ps (notes ++ List.replicate ps.length [])

theorem complete {ps : List Pair} (wf : WellFormed ps) (notes : List Note) :
    Dense (lines ps notes) ps := by
  apply dense wf
  rw [List.length_append,List.length_replicate]
  exact Nat.le_add_left _ _

theorem Dense.length {ss : List String} {ps : List Pair} (src : Dense ss ps) :
    ss.length = ps.length := by
  induction src with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.StringCasePlane
