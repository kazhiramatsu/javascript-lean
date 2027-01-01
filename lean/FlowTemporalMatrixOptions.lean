import FlowTemporalMatrixRows
import FlowTemporalOptionsAccess
import FlowTemporalDenseDuration

/-!
Check the property lookup and the decision of every difference option in
the prescribed order. In particular a successful read cannot mask a
later failed validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalDistance (request Checked Reads)
open TemporalOptionsComposition (access access_iff)
open Options (Measure)
open Values (Text)
variable {order : List Options.Step} {unit : Measure} {name : Text} {family : Family}

def inspectOption (j : ObjectId) (name : Text) (s : Options.Step) : Plan S :=
  after (expect (access j (request.lookup name) s) ())
    fun _ _ => s.check .difference (request.lookup name) = .next

theorem option_iff {s : Options.Step} :
    Pass (inspectOption j name s) w a t b ↔
    TemporalOptions.Access w j (request.lookup name) s ∧
      s.check .difference (request.lookup name) = .next ∧ w = t ∧ b = a := by
  rw [inspectOption,after_iff,expect_iff,access_iff]
  exact ⟨fun ⟨⟨⟨seen,same⟩,eq⟩,go⟩ => ⟨seen,go,same,eq⟩,
    fun ⟨seen,go,same,eq⟩ => ⟨⟨⟨seen,same⟩,eq⟩,go⟩⟩

theorem read_order (h : Pass (series (inspectOption j name) order) w a t b) :
    Reads w j name order (Options.untilError .difference (request.lookup name) order) ∧
      w = t ∧ b = a := by
  induction order generalizing w a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := skip_iff.mp h
    exact ⟨.nil,rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨m,l,first,rest⟩ := seq_iff.mp h
    obtain ⟨read,yes,rfl,rfl⟩ := option_iff.mp first
    obtain ⟨all,eq,same⟩ := ih rest
    rw [TemporalOptions.until_cons,ite_eq_left yes]
    exact ⟨.next read yes all,eq,same⟩

theorem read_all {keys : List Options.Field} (h : Reads w j name order keys) (a : Calendars) :
    Pass (series (inspectOption j name) order) w a w a := by
  induction h with
  | nil => exact skip_iff.mpr ⟨rfl,rfl⟩
  | next read yes _ ih =>
    exact seq_iff.mpr ⟨w,a,option_iff.mpr ⟨read,yes,rfl,rfl⟩,ih⟩

def options (j : ObjectId) (family : Family) (name : Text) (unit : Measure) : Plan S :=
  match Options.readOrder .difference family with
  | none => abort
  | some steps => after (series (inspectOption j name) steps)
      fun _ _ => Options.unitName name = some unit

theorem options_iff :
    Pass (options j family name unit) w a t b ↔ Checked w j family name unit ∧ w = t ∧ b = a := by
  rw [options]
  cases order : Options.readOrder .difference family with
  | none =>
    rw [abort_iff]
    constructor
    · exact False.elim
    · rintro ⟨⟨_,_,hit,_⟩,_⟩; rw [order] at hit; cases hit
  | some steps =>
    rw [after_iff]
    constructor
    · rintro ⟨ran,nameOK⟩
      obtain ⟨read,eq,same⟩ := read_order ran
      exact ⟨⟨nameOK,steps,order,read⟩,eq,same⟩
    · rintro ⟨⟨nameOK,ls,hit,reads⟩,rfl,rfl⟩
      rw [order] at hit
      cases hit
      exact ⟨read_all reads _,nameOK⟩

end JsProof.Test262.TemporalMatrixComposition
