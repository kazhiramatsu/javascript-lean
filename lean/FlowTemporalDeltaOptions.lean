import FlowTemporalDeltaDispatch

/-!
Execute the option plan one get or validation at a time. The read log
is forced by the successful checks in source order. The position of
the first error cannot be bypassed by a later successful validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalOptions (Access fieldKey optionValue logRead)
open TemporalInvalidComposition (test_step)
variable {opts : Args} {kind : Options.Kind} {step : Options.Step}
  {steps more : List Options.Step} {fields : List Options.Field} {f : Family}

def inspect (i : ObjectId) (opts : Args) : Options.Step → Code S Unit
  | .get field => checkAt 2 i (fieldKey field) (optionValue (opts.lookup field))
  | .validate .. => .done ()

theorem inspect_iff :
    Runs sys (inspect i opts step) w () t ↔ Access w i opts.lookup step ∧ w = t := by
  cases step with
  | get => rw [inspect,checkAt_iff]; exact Iff.rfl
  | validate => rw [inspect,Runs.done_iff,Access,and_iff_right rfl,true_and]

def probe (i : ObjectId) (opts : Args) (kind : Options.Kind) (s : Options.Step) : Code S Unit :=
  seq (inspect i opts s) (ensure (decide (s.check kind opts.lookup = .next)))

theorem probe_iff : Runs sys (probe i opts kind step) w () t ↔
    Access w i opts.lookup step ∧ step.check kind opts.lookup = .next ∧ w = t := by
  rw [probe,seq_iff]
  constructor
  · rintro ⟨_,get,rest⟩
    obtain ⟨hit,rfl⟩ := inspect_iff.mp get
    rw [ensure_iff,decide_eq_true_eq] at rest
    exact ⟨hit,rest⟩
  · rintro ⟨hit,ok,rfl⟩
    exact ⟨_,inspect_iff.mpr ⟨hit,rfl⟩,ensure_iff.mpr ⟨decide_eq_true ok,rfl⟩⟩

def scan (i : ObjectId) (opts : Args) (kind : Options.Kind) (steps : List Options.Step) :
    Code S Unit :=
  Flow.Series.compile (probe i opts kind) steps

theorem log_exact (read : TemporalRound.Reads w i opts kind steps fields) :
    fields = Options.untilError kind opts.lookup steps := by
  induction read with
  | nil => rfl
  | next _ good _ ih => rw [TemporalOptions.until_cons,ite_eq_left good,ih]

theorem scan_iff :
    Runs sys (scan i opts kind steps) w () t ↔
    TemporalRound.Reads w i opts kind steps (Options.untilError kind opts.lookup steps) ∧ w = t := by
  induction steps with
  | nil =>
    rw [scan,Flow.Series.empty]
    exact (and_iff_right TemporalRound.Reads.nil).symm
  | cons s ss ih =>
    rw [scan,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨hit,ok,rfl⟩ := probe_iff.mp one
      obtain ⟨other,same⟩ := ih.mp tail
      rw [TemporalOptions.until_cons,ite_eq_left ok]
      exact ⟨.next hit ok other,same⟩
    · rintro ⟨read,same⟩
      have anyLog : ∃ fields, TemporalRound.Reads w i opts kind (s::ss) fields := ⟨_,read⟩
      obtain ⟨_,h⟩ := anyLog
      cases h with
      | next hit ok next =>
        have eq := log_exact next
        rw [eq] at next
        exact ⟨_,probe_iff.mpr ⟨hit,ok,rfl⟩,ih.mpr ⟨next,same⟩⟩

theorem scan_append :
    Trace (scan i opts kind (steps ++ more)) w () t ↔
      ∃ v, Trace (scan i opts kind steps) w () v ∧ Trace (scan i opts kind more) v () t :=
  Flow.Series.trace_append

def settings (i : ObjectId) (hours : Bool) (m : Mode) (x : Text) (f : Family) : Code S Unit :=
  match Options.readOrder .difference f with
  | none => .blocked "no difference options for receiver family"
  | some steps => scan i (args hours m x) .difference steps

theorem settings_iff :
    Runs sys (settings i hours m x f) w () t ↔ SettingsReadAfter w i hours m x f ∧ w = t := by
  rw [settings,SettingsReadAfter]
  cases order : Options.readOrder .difference f with
  | none =>
    exact ⟨fun bad => (by cases bad),fun ⟨⟨_,bad,_⟩,_⟩ => by cases bad⟩
  | some steps =>
    rw [scan_iff]
    exact and_congr_left' ⟨fun hit => ⟨_,rfl,hit⟩,fun ⟨_,eq,hit⟩ => by cases eq; exact hit⟩

end JsProof.Test262.TemporalDeltaComposition
