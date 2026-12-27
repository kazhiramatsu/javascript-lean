import ObjectStringSubstrPlan
import Test262StringReader

/-! The Annex B intrinsic is supplied only in an enabled realm.
There is no modification to the core String method catalogue. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringAnnexSubstr
open Objects.Strings
open StringScripts (World Statement)

def entry : Properties.Method := ⟨["String","prototype"],"substr","substr",2⟩

def table (annexB : Bool) (root : String) : Properties.Table :=
  if annexB && root == "String" then [entry] else []

theorem table_at (enabled : Bool) :
    entry ∈ table enabled "String" ↔ enabled = true := by
  cases enabled
  · constructor <;> intro h <;> cases h
  · exact ⟨fun _ => rfl,fun _ => .head _⟩

inductive Method where
  | substr

def library (annexB : Bool) : StringScripts.Library Method where
  resolve name := if annexB && name == "substr" then some .substr else none
  name _ := "substr"
  arity _ := 2
  plan _ := Substr.plan

abbrev Program := StringScripts.Program

def checkIn (enabled : Bool) (p : Program) :=
  enabled && StringScripts.check (library enabled) p

def check := checkIn true

def Verified (p : Program) :=
  StringScripts.calls p = true ∧
    ∀ enabled : Bool, (checkIn enabled p = true ↔ enabled = true) ∧
      (enabled = true → entry ∈ table enabled "String" ∧
        ∃ t, StringScripts.Runs (library enabled) StringScripts.initial p t)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have valid : StringScripts.check (library true) p = true := ok
  obtain ⟨used,ran⟩ := (Bool.and_eq_true ..).mp valid
  refine ⟨used,?_⟩
  intro enabled
  constructor
  · cases enabled
    · exact ⟨fun h => h,fun h => h⟩
    · exact ⟨fun _ => rfl,fun _ => ok⟩
  · intro yes
    subst enabled
    refine ⟨(table_at true).mpr rfl,?_⟩
    cases hit : StringScripts.run (library true) StringScripts.initial p with
    | none => rw [hit] at ran;cases ran
    | some t => exact ⟨t,StringScripts.runs hit⟩

end JsProof.Test262.StringAnnexSubstr
