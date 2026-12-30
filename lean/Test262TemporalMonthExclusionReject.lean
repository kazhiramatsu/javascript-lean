import Test262TemporalMonthExclusionRead

/-!
All constructions here have complete well-typed arguments. For a
supplied year identify the real plan whose month lookup fails. For
every request prove that no plan can realize the supplied month code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {f : Family}
variable {x : Request} {inside : Bool} {i : Nat}

def Missing (x : Request) :=
  Absent .hebrew x.code ∧
    ∀ y : Nat, x.year = some y → ∃ z, Civil.System.hebrew.plan y = some z ∧ z.ordinal x.code = none

theorem missing (valid : ready f x) (bad : excluded .hebrew x.code) : Missing x := by
  rw [excluded,Bool.and_eq_true,Bool.not_eq_true'] at bad
  have all := absent bad.2
  refine ⟨all,?_⟩
  intro y h
  rw [ready,h] at valid
  have supplied := (Bool.and_eq_true_iff.mp valid).2
  cases data : Civil.System.hebrew.plan y with
  | none => rw [data] at supplied; cases supplied
  | some z => exact ⟨z,rfl,noOrdinal all data⟩

structure Threw (strict : Bool) (r : Realm) (f : Family) (inside : Bool) (x : Request)
    (w t : World S) : Prop where
  valid : ready f x
  code : TemporalMonthBound.wellFormed x.code
  impossible : Missing x
  method : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  caught : ∃ u v, LiteralObject r w (fields f inside x) u ∧ OptionsObject r u x.mode v ∧
    TemporalInvalid.Caught r v t

theorem rejects (strict : Bool) (live : Live r (site f) w) (ok : test f inside x) :
    ∃ t, Threw strict r f inside x w t ∧ w.extendsHeap t := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨u,bag,e⟩ := TemporalMonthBound.literal r w ok.2
  obtain ⟨v,mode,g⟩ := TemporalMonthBound.option r u x.mode
  have kept := World.append e g
  obtain ⟨t,caught,h⟩ := TemporalInvalid.caught (live.preserved kept)
  have good := ok.1.1
  have bad := ok.1.2
  have formed := (Bool.and_eq_true_iff.mp bad).1
  exact ⟨t,⟨good,formed,missing good bad,live.resolved strict,u,v,bag,mode,caught⟩,World.append kept h⟩

inductive Initial (strict : Bool) (r : Realm) (f : Family) : World S → List Request → World S → Prop where
  | done {w : World S} : Initial strict r f w [] w
  | next {w u t : World S} {x : Request} {xs} : Threw strict r f false x w u →
    Initial strict r f u xs t → Initial strict r f w (x::xs) t

theorem initial {xs : List Request} (strict : Bool) (live : Live r (site f) w)
    (ok : xs.all (test f false)) : ∃ t, Initial strict r f w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,first,e⟩ := rejects strict live ok.1
    obtain ⟨t,rest,g⟩ := ih (live.preserved e) ok.2
    exact ⟨t,.next first rest,World.append e g⟩

end JsProof.Test262.TemporalMonthExclusion
