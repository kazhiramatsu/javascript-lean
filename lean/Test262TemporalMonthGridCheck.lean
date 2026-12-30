import Test262TemporalMonthGridRead

/-!
Check the precise length and value of every record, the ISO computation, and conversion of the original receiver to text. A direct receiver is also the target of the getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

def shaped (a : Row) : Bool :=
  match a.shape with
  | .fields xs _ _ => decide (a.inputs.length = xs.length)
  | _ => true

def correct (s : Site) (a : Row) :=
  decide (a.site = s) && a.observation.expected.safe && shaped a &&
    decide ((a.data 0).length ≤ Arrays.maxLength) &&
    a.source.evaluate.any fun v => (project a.utc v).any fun y =>
      y.valid && decide (Projection.read y s.field = some a.observation.expected) &&
        (Render.encode .auto v).isSome

def check (p : Program) :=
  TemporalGetter.registered p.site.field (TemporalAPI.getters p.site.family.name) &&
    decide (p.rows.length ≤ Arrays.maxLength) && p.rows.all (correct p.site)

structure Valid (s : Site) (a : Row) (v y : Payload) : Prop where
  site : a.site = s
  exact : a.observation.expected.Exact
  arity : ∀ xs use args, a.shape = .fields xs use args → a.inputs.length = xs.length
  size : ∀ i, (a.data i).length ≤ Arrays.maxLength
  converted : Converted a.source v
  origin : Origin a.utc v y
  allowed : y.valid = true
  read : Projection.read y s.field = some a.observation.expected
  print : ∃ text, Render.encode .auto v = some text

theorem valid (ok : correct s a = true) : ∃ v y, Valid s a v y := by
  simp only [correct,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨site,safe⟩,form⟩,size⟩,run⟩ := ok
  cases cv : a.source.evaluate with
  | none => rw [cv] at run; cases run
  | some v =>
    rw [cv] at run
    change (project a.utc v).any _ = true at run
    cases pv : project a.utc v with
    | none => rw [pv] at run; cases run
    | some y =>
      rw [pv] at run
      obtain ⟨first,render⟩ := Bool.and_eq_true_iff.mp run
      obtain ⟨live,read⟩ := Bool.and_eq_true_iff.mp first
      refine ⟨v,y,of_decide_eq_true site,Scalar.exact safe,?_,?_,TemporalAccessor.converted cv,
        projected pv,live,of_decide_eq_true read,?_⟩
      · intro xs use args eq
        rw [shaped,eq] at form
        exact of_decide_eq_true form
      · intro i
        have len := of_decide_eq_true size
        unfold Row.data at len ⊢
        generalize a.shape = sh at len ⊢
        cases sh <;> exact len
      · cases fmt : Render.encode .auto v with
        | none => rw [fmt] at render; cases render
        | some text => exact ⟨text,rfl⟩

theorem Valid.direct (h : Valid s a v y) (early : a.early = true) :
    y = v ∧ a.source.family = s.family := by
  have utc : a.utc = false := by
    unfold Row.utc
    unfold Row.early at early
    generalize a.shape = sh at early ⊢
    cases sh <;> first | rfl | cases early
  have used : a.observation.receiver.family = s.family := congrArg Site.family h.site
  change (if a.utc then Family.zonedDateTime else a.source.family) = s.family at used
  rw [utc] at used
  have eq := h.origin
  rw [utc] at eq
  cases eq
  exact ⟨rfl,used⟩

end JsProof.Test262.TemporalMonthGrid
