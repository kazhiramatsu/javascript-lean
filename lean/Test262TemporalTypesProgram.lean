import Test262TemporalTypesInvoke

/-!
A Script binds an array of invalid options, optionally constructs a
receiver, and may test an omitted argument before the loop. No empty
loop or empty assertion list can establish a proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalInvalid (Fixture)

structure Program where
  site : Site
  samples : List Sample
  binding : Option Fixture
  missing : Bool
  attempts : List Attempt
  deriving Lean.ToExpr

def omitted : Attempt := ⟨.none,.type⟩

def missingOK (s : Site) (missing : Bool) : Bool :=
  if missing then Attempt.ok s omitted && wrong (parameter s) .undef else true

def matchesReceiver (p : Program) :=
  if p.site.op.proto then TemporalInvalid.initialized p.site.family p.binding
  else p.binding.isNone

def check (p : Program) :=
  p.site.target.admitted && matchesReceiver p && TemporalInvalid.prepared p.site p.binding &&
  decide (p.samples.length ≤ Arrays.maxLength) && !p.samples.isEmpty &&
  p.samples.all (excluded (parameter p.site)) && missingOK p.site p.missing &&
  !p.attempts.isEmpty && p.attempts.all (Attempt.ok p.site)

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  mode : matchesReceiver p = true
  setup : TemporalInvalid.prepared p.site p.binding = true
  small : p.samples.length ≤ Arrays.maxLength
  samples : p.samples.isEmpty = false
  wrongType : p.samples.all (excluded (parameter p.site)) = true
  omitted : missingOK p.site p.missing = true
  attempts : p.attempts.isEmpty = false
  accepted : p.attempts.all (Attempt.ok p.site) = true

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨listed,mode⟩,setup⟩,small⟩,samples⟩,bad⟩,miss⟩,attempts⟩,accepted⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,mode,setup,small,samples,bad,miss,attempts,accepted⟩

inductive Calls (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (i : ObjectId)
    (x : V) : List Attempt → World S → World S → Prop where
  | nil : Calls strict r e s i x [] w w
  | more {a as w u t} : Invoke strict true r e s i a x w u →
      Calls strict r e s i x as u t → Calls strict r e s i x (a::as) w t

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {a : Attempt} {x : V} {strict : Bool} {p : Program}

theorem calls (strict : Bool) (h : Context r e s w i) (bad : wrong (parameter s) x = true)
    {as} (ok : as.all (Attempt.ok s) = true) :
    ∃ t, Calls strict r e s i x as w t ∧ w.extendsHeap t := by
  induction as generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,hit,wu⟩ := invoke strict true h ok.1 bad (fun impossible => by cases impossible)
    obtain ⟨t,rest,ut⟩ := ih (h.preserved wu) ok.2
    exact ⟨_,.more hit rest,World.append wu ut⟩

def Initial (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i : ObjectId)
    (w t : World S) :=
  if p.missing then Invoke strict false r e p.site i omitted .undef w t else w = t

theorem initial (strict : Bool) (h : Context r e p.site w i) (ok : Checked p) :
    ∃ t, Initial strict r e p i w t ∧ w.extendsHeap t := by
  have checked := ok.omitted
  unfold Initial
  rw [missingOK] at checked
  by_cases miss : p.missing = true
  · rw [ite_eq_left miss,Bool.and_eq_true] at checked
    obtain ⟨t,call,wt⟩ := invoke strict false h checked.1 checked.2 (fun _ => rfl)
    refine ⟨t,?_,wt⟩
    rw [ite_eq_left miss]
    exact call
  · refine ⟨w,?_,World.unchanged _⟩
    rw [ite_eq_right miss]

end JsProof.Test262.TemporalTypes
