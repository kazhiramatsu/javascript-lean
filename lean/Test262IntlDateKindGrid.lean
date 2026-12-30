import Test262IntlDateKindConvert
import ObjectIntlEntryPairs
import ObjectIntlDigitsAccess

/-!
Relate both nested Object.entries loops to the original ordinary keys and the ordered entry pairs. The matrix omits exactly the diagonal. Its assertion message prefix is shared across both actual methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open Intl.Options (ascii)
open Intl.DateKind (receiver)
open Intl.EntryPairs (Preserves Origin Visit)
open Temporal (Family)

namespace Grid
abbrev Tag := Option Family

def domain : List Tag := none :: (Scenario.grid 0).order.map some
def name : Tag → String
  | none => "date"
  | some f => label f
def object : Tag → Objects.Value
  | none => date
  | some f => receiver f

def rows := domain.map (fun a => (name a,object a))
def fields : Enumerate.Fields := rows.map (fun p => (ascii p.1,p.2))
def source := Intl.Digits.Access.literal rows
def h : Heap Unit :=
  ⟨[{},Intl.BindPair.parent,Intl.BindPair.proto,source] ++ List.replicate 21 ({prototype:=some 0} : Object),()⟩

def owns (x : Text × Objects.Value) :=
  decide (source.own (.string x.1) = some (.fresh x.2))

theorem origin : Origin h 3 fields := by
  have all : fields.all owns = true := by kernel_rfl
  refine ⟨⟨rfl,rfl,rfl⟩,?_,source,rfl,?_,?_⟩
  · change 8 ≤ Arrays.maxLength
    decide
  · kernel_rfl
  · intro p mem
    exact of_decide_eq_true ((Values.checked_all ..).mp all p mem)

def Nested : Prop :=
  ∃ t j ids, Visit h t 3 fields j ids ∧
    ∀ u, Preserves t u → ∃ z k vs, Visit u z 3 fields k vs ∧ k ≠ j

theorem nested : Nested := by
  obtain ⟨t,j,ids,outer⟩ := Intl.EntryPairs.visited origin
  obtain ⟨mid,_,_,allocated,_⟩ := outer.created
  obtain ⟨o,node,_⟩ := (Enumerate.created allocated).shape
  refine ⟨t,j,ids,outer,?_⟩
  intro u extends_
  obtain ⟨z,k,vs,inner⟩ :=
    Intl.EntryPairs.visited ((origin.later outer.kept).later extends_)
  refine ⟨z,k,vs,inner,?_⟩
  intro equal
  have next := inner.fresh
  rw [equal,extends_ node] at next
  cases next

def eligible : Tag → Bool
  | none => true
  | some family => decide (family ≠ .duration)

theorem ready {f : Family} (seen : some f ∈ domain) : f ≠ .duration :=
  of_decide_eq_true (show decide (f ≠ .duration) = true from
    (Values.checked_all eligible domain).mp (by kernel_rfl) _ seen)

def message (a b : Tag) :=
  "formatRange: bad arguments (" ++ name a ++ " and " ++ name b ++ ")"

def sequence := domain.flatMap fun a =>
  domain.filterMap fun b => if name a = name b then none else some (a,b)

def Distinct (a b : Tag) :=
  (name a ≠ name b) ∧ a ∈ domain ∧ b ∈ domain


theorem selected {p : Tag × Tag} (hit : p ∈ sequence) : Distinct p.1 p.2 := by
  have property : sequence.all (fun q => decide (name q.1 ≠ name q.2) &&
      decide (q.1 ∈ domain) && decide (q.2 ∈ domain)) = true := by kernel_rfl
  have proof := (Values.checked_all ..).mp property p hit
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq] at proof
  exact ⟨proof.1.1,proof.1.2,proof.2⟩

theorem rejected {a b : Tag} (seen : Distinct a b) (parts n) :
    Rejected parts n 0 (object a) (object b) 0 := by
  obtain ⟨ne,left,right⟩ := seen
  cases a <;> cases b
  · exact False.elim (ne rfl)
  · exact afterDate (ready right)
  · exact beforeDate (ready left)
  · exact different (ready left) (ready right)
      (fun eq => ne (congrArg (fun f => name (some f)) eq))

def assertions := sequence.map (fun p => (object p.1,object p.2,message p.1 p.2))

theorem each {parts n} {a} (hit : a ∈ assertions) : Rejected parts n 0 a.1 a.2.1 0 := by
  have all : ∀ ps : List (Tag × Tag), (∀ p ∈ ps, Distinct p.1 p.2) →
      a ∈ ps.map (fun p => (object p.1,object p.2,message p.1 p.2)) →
      Rejected parts n 0 a.1 a.2.1 0 := by
    intro ps
    induction ps with
    | nil => intro _ h;cases h
    | cons p ps ih =>
      intro good member
      cases member with
      | head => exact rejected (good p (.head _)) _ _
      | tail _ m => exact ih (fun x seen => good x (.tail _ seen)) m
  exact all sequence (fun _ item => selected item) hit

structure Covered (parts : Bool) (n : Nat) : Prop where
  dateConversion : ReadsDate parts n 0
  entries : Nested
  count : sequence.length = 56
  branches : ∀ a b, Distinct a b → Rejected parts n 0 (object a) (object b) 0
  trace : ∀ a ∈ assertions, Rejected parts n 0 a.1 a.2.1 0

theorem covered (parts n) : Covered parts n :=
  ⟨readsDate parts n 0,nested,by kernel_rfl,fun _ _ seen => rejected seen parts n,
    fun _ hit => each hit⟩

end Grid
end JsProof.Test262.IntlDateKind
