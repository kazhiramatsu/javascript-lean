import ObjectIntlCivilEraGroup

/-!
The first failing comparison is the cardinality check after two
Gregorian and two Islamic civil dates. The two normal scans before
it run with an identical Islamic label. The trace concerns only
the executed prefix and makes no claim about later native calendars.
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

def gregory : Group := ⟨.fixed .gregory,[.ym100,.y2025]⟩
def civil : Group := ⟨.fixed .civil,[.y600,.y2025]⟩

def translated (k : Text) :=
  if k = ascii "bce" then ascii "Before Christ" else ascii "Anno Domini"

def display : List Text := [ascii "Before Christ",ascii "Anno Domini"]

def checksBefore (a b : Group) := a.years.length * 5 + 1 + b.years.length * 5

structure Prefix (a b : Group) (label : Text) : Prop where
  first : DateAccess.Visited (calendar a.system)
  earlier : Years a.system translated a.years display
  distinct : ∀ id reg, Construct id reg [] display 2
  next : DateAccess.Visited (calendar b.system)
  differingCodes : keys b.system b.years = some [ascii "bh",ascii "ah"]
  sameLabels : Years b.system (fun _ => label) b.years [label,label]
  collected : ∀ id reg, Construct id reg [] [label,label] 1
  normalChecks : checksBefore a b = 21
  failure : 1 ≠ b.years.length

theorem collapsed (label : Text) :
    (collect [] [label,label]).length = 1 := by
  rw [collect,keep,collect,keep,ite_eq_left rfl,collect];rfl

theorem prefixOf {label} (shown : label ≠ []) : Prefix gregory civil label := by
  have first : keys gregory.system gregory.years = some [ascii "bce",ascii "ce"] :=
    by kernel_rfl
  have second : keys civil.system civil.years = some [ascii "bh",ascii "ah"] :=
    by kernel_rfl
  have visible : ∀ k, translated k ≠ [] := by
    intro k
    unfold translated
    split <;> decide
  refine ⟨DateAccess.visited _,visit first translated (fun k _ => visible k),?_,
    DateAccess.visited _,second,visit second (fun _ => label) (fun _ _ => shown),?_,rfl,by decide⟩
  · intro id reg
    exact formed id reg [] display
  · intro id reg
    have run := formed id reg [] [label,label]
    rw [collapsed] at run
    exact run

def FirstDifference : List Group → Prop
  | a::b::_ => Prefix a b (ascii "AH") ∧ Prefix a b (ascii "Anno Hegirae")
  | _ => False

def firstPair : List Group → Bool
  | a::b::_ => decide (a = gregory) && decide (b = civil)
  | _ => false

theorem difference {gs} (isPair : firstPair gs = true) : FirstDifference gs := by
  obtain _|⟨a,_|⟨b,tail⟩⟩ := gs <;> try cases isPair
  rw [firstPair,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at isPair
  obtain ⟨rfl,rfl⟩ := isPair
  exact ⟨prefixOf (by decide),prefixOf (by decide)⟩

end JsProof.Objects.Intl.CivilEra
