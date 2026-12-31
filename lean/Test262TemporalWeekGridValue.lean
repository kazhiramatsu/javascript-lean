import Test262TemporalWeekGridRead

/-!
Recover the exact receiver, the optional UTC projection and the inherited property. An interpolated message must be renderable. For the global receiver require the BigInt evaluation to agree with its stored epoch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}

def project (utc : Bool) (v : Payload) : Option Payload :=
  if utc then
    match v with
    | .dateTime d t => some (.zonedUTC (d.utc t))
    | _ => none
  else some v

inductive Origin : Bool → Payload → Payload → Prop where
  | same (data : Payload) : Origin false data data
  | utc (d : Date) (t : Time) : Origin true (.dateTime d t) (.zonedUTC (d.utc t))

theorem projected {utc : Bool} (ok : project utc v = some y) : Origin utc v y := by
  cases utc with
  | false => cases ok; exact .same _
  | true => cases v <;> cases ok; exact .utc _ _

theorem Origin.family (h : Origin x.utc v y) (old : Converted x.input v) :
    y.family = x.family := by
  rw [Receiver.family]
  generalize x.utc = b at *
  cases h
  · exact old.spec.1
  · rfl

def showable (a : Row) (y : Payload) :=
  if a.render then (Render.encode .auto y).isSome else true

def matchesBinding (a : Row) (y : Payload) :=
  match a.binding with
  | .globalVar expr => match y with
    | .zonedUTC ns => decide (expr.value = ns)
    | _ => false
  | _ => true

def correct (s : Site) (a : Row) :=
  decide (a.site = s) && a.expected.safe &&
    a.receiver.input.evaluate.any fun v => (project a.receiver.utc v).any fun y =>
      y.valid && decide (Projection.read y s.field = some a.expected) &&
        showable a y && matchesBinding a y

structure Valid (s : Site) (a : Row) : Prop where
  site : a.site = s
  exact : a.expected.Exact
  source : ∃ v y, Converted a.receiver.input v ∧ Origin a.receiver.utc v y ∧
    y.valid = true ∧ Projection.read y s.field = some a.expected ∧
    (a.render = true → ∃ text, Render.encode .auto y = some text) ∧
    ∀ expr, a.binding = .globalVar expr → ∃ ns, y = .zonedUTC ns ∧ TemporalDayEdge.Evaluates expr ns

theorem valid (ok : correct s a = true) : Valid s a := by
  rw [correct,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1,Scalar.exact ok.1.2,?_⟩
  have h := ok.2
  cases c : a.receiver.input.evaluate with
  | none => rw [c] at h; cases h
  | some v =>
    rw [c] at h
    change (project a.receiver.utc v).any _ = true at h
    cases proj : project a.receiver.utc v with
    | none => rw [proj] at h; cases h
    | some y =>
      rw [proj] at h
      obtain ⟨left,binding⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨first,render⟩ := Bool.and_eq_true_iff.mp left
      obtain ⟨good,read⟩ := Bool.and_eq_true_iff.mp first
      refine ⟨v,y,TemporalAccessor.converted c,projected proj,good,of_decide_eq_true read,?_,?_⟩
      · intro yes
        rw [showable,yes] at render
        cases rendered : Render.encode .auto y with
        | none => rw [rendered] at render; cases render
        | some text => exact ⟨text,rfl⟩
      · intro expr name
        rw [matchesBinding,name] at binding
        cases y <;> try solve | cases binding
        rename_i ns
        have eq : expr.value = ns := of_decide_eq_true binding
        exact ⟨_,rfl,eq ▸ TemporalDayEdge.evaluated expr⟩

end JsProof.Test262.TemporalWeekGrid
