import Test262IntlTemporalArabicRead
import Test262IntlTemporalLimitRun

/-!
Both endpoints are admitted by the plain constructor. The upper date
finishes its two assertions before the first observed failing attempt.
A hypothetical midnight check illustrates the distinction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalArabic
open Values (Text Number)
open Objects


open Intl.TemporalArabic
open Intl.Options (ascii)
open Intl.TemporalWall (included)

open Intl.TemporalLimit (civil)
open IntlTemporalLimit (Made Lower make)
open Temporal (World)

def options : Intl.Digits.Access.Entries :=
  fields.map fun (k,v) => (k,Intl.DateConflict.txt (ascii v))

def Bound := ∀ proto w, ∃ i t j u,
  Made proto none .date true w i t ∧ Made proto none .date false t j u ∧
  i ≠ j ∧ w.extendsHeap u

theorem constructed : Bound := by
  intro proto w
  obtain ⟨i,t,hi⟩ := make proto none .date true w
  obtain ⟨j,u,lo⟩ := make proto none .date false t
  refine ⟨_,_,_,_,hi,lo,?_,World.append hi.created.2.2.2.2.2.2 lo.created.2.2.2.2.2.2⟩
  have node := hi.created.2.2.1
  intro eq
  rw [eq,lo.created.2.1] at node
  cases node

def Earlier (p : Program) (high : Text) :=
  included high p.highDay = .flag true ∧ included high p.highMonth = .flag true

structure Passed (p : Program) : Prop where
  getters : Intl.DateAccess.Visited options
  bound : ∀ proto fn state, Intl.DateAccess.Received proto fn state
  created : Bound
  alphabet : table ∈ Intl.SystemDigits.table
  available : ∀ b, Layout b (literal b)
  initial : Earlier p (literal true)
  normal : ∀ x y, Layout true x → Layout false y → Earlier p x ∧ included y p.lowDay = .flag true
  alternative : Temporal.validInstant ((civil .date true).utc {}) = true ∧ Lower

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  have hi : ∀ x, Layout true x → Earlier p x := by
    intro x h
    rw [Earlier,ok.1,ok.2.1]
    exact ⟨stringHit h.2.2,stringHit h.2.1⟩
  refine ⟨Intl.DateAccess.visited _,Intl.DateAccess.received,constructed,listed,witness,
    hi _ (witness true),?_,IntlTemporalLimit.lower.separate.1,IntlTemporalLimit.lower⟩
  intro x y a b
  rw [ok.2.2]
  exact ⟨hi _ a,stringHit b.2.2⟩

end JsProof.Test262.IntlTemporalArabic
