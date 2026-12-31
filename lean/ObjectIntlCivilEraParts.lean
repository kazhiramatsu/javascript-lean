import ObjectIntlCivilEraCodes
import ObjectIntlCivilEraSet
import ObjectIntlLunarFieldsSearch
import ObjectArrayEnds

/-!
The observed field pattern is year, literal, era. Both spelling and
literal punctuation are parameters. A string found by the era callback
also occurs in the formatted text, for every possible year spelling.
The two era-free systems instead return a relatedYear and a yearName.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Temporal.Civil (System)
open Values (Text)
open Options (ascii)
open NumberSpan (Item textValue render)
open TemporalWall (heap part)
open LunarFields (find owns)

def calendar (s : System) : Digits.Access.Entries :=
  [("calendar",textValue (ascii s.name)),("era",textValue (ascii "long")),
   ("year",textValue (ascii "numeric"))]

def selection (ps : List Item) (k : String) (out : Option Text) :=
  LunarFields.Search (heap false ps) false (owns none (ascii k)) 0 ps out

def standard (a gap tag : Text) := [part .shared "year" a,part .shared "literal" gap,
  part .shared "era" tag]

def unlabelled (a b c d : Text) :=
  [part .shared "relatedYear" a,part .shared "literal" b,part .shared "yearName" c,
   part .shared "literal" d]

def Initializes (y : Year) :=
  Dates.Construct (.millis 0) (.finite 0) ∧ Setters y ∧ LunarCycle.Received y.time

theorem initialized (y) : Initializes y :=
  ⟨(Dates.construct (x:=.millis 0) (e:=.finite 0) rfl).1,set _,converted _⟩

structure Assertions (a gap label : Text) : Prop where
  era : selection (standard a gap label) "era" (some label)
  nonempty : 0 < label.length
  stored : ∀ i n, (ArrayEnds.insert i n n [textValue label]).script =
    [.put i n (textValue label),.resize i (n+1)]
  contained : TemporalWall.included (render (standard a gap label)) label = .flag true
  year : selection (standard a gap label) "year" (some a)

theorem assertions (a gap label : Text) (present : label ≠ []) :
    Assertions a gap label := by
  have small : (standard a gap label).length ≤ Arrays.maxLength := by
    change 3 ≤ Arrays.maxLength; decide
  have visible : 0 < label.length := by
    cases label with
    | nil => exact False.elim (present rfl)
    | cons _ xs => exact Nat.zero_lt_succ _
  refine ⟨LunarFields.ordered _ false small,visible,
    fun i n => ?_,?_,LunarFields.ordered _ false small⟩
  · rw [ArrayEnds.push];rfl
  · change TemporalWall.included (a ++ (gap ++ (label ++ []))) label = .flag true
    rw [← List.append_assoc,← List.append_assoc]
    exact TemporalWall.inside ..

def Unlabelled (s : System) (y : Year) :=
  DateAccess.Visited (calendar s) ∧ Initializes y ∧ code s y = none ∧
  ∀ a b c d, selection (unlabelled a b c d) "era" none

theorem absent {s y} (no : code s y = none) : Unlabelled s y := by
  refine ⟨DateAccess.visited _,initialized _,no,fun a b c d => ?_⟩
  have small : (unlabelled a b c d).length ≤ Arrays.maxLength := by
    change 4 ≤ Arrays.maxLength; decide
  exact LunarFields.ordered _ false small

end JsProof.Objects.Intl.CivilEra
