import Test262TemporalGregorianState

/-!
Resolve the getter against the selected prototype, bind the fresh
instance in the current Script, and compare exactly representable
values. Quantify over initial lexical targets and calendar stores.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalGregorian
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalAccessor (Row Realm Source Site Live Lookup)
open Objects.Temporal.Gregorian (Zone)
open Projection (Scalar)

variable {S : Type} {r : Realm} {s : Site} {w t : World S}
  {i : ObjectId} {v : Payload} {z : Zone} {x : Scalar}

abbrev Program := Row

def exposed (a : Row) :=
  match extract a.input with
  | none => false
  | some (z,v) => decide (Gregorian.read v z a.field = some a.expected)

def check (a : Program) :=
  TemporalGetter.registered a.field (TemporalAPI.getters a.site.family.name) &&
    a.expected.safe && decide (TemporalAccessor.names [a]).Nodup &&
    a.typeTest.isNone && exposed a

open TopLevel (Env)
open TopLevel.Constants (Declared Pending)
open TemporalAccessor (names Bind)

structure Executed (strict : Bool) (r : Realm) (a : Row) (global : Object)
    (w t : World S) (σ τ : Entries) (i : ObjectId) : Prop where
  listed : a.field ∈ TemporalAPI.getters a.site.family.name
  exact : a.expected.Exact
  calendar : CalendarId.known Gregorian.id = true
  bindings : ∃ e f, Declared strict (names [a]) ⟨global,[]⟩ e ∧
    Pending e (names [a]) ∧ Bind strict i a.binding e f ∧ f.target = global
  lookedUp : Lookup strict r w a.input
  made : ∃ z v, Converted a.input z v ∧ w.create r.proto v = some (i,t) ∧
    w.Created r.proto v i t ∧ τ = add σ i z ∧ τ i = some ⟨Gregorian.id,z⟩ ∧
    Gregorian.read v z a.field = some a.expected
  getter : Obtained r a.site t τ i a.expected
  unchanged : ∀ j o, w.heap.node j = some o → τ j = σ j
  frame : w.extendsHeap t

def Verified (strict : Bool) (a : Program) :=
  ∀ (S : Type) (r : Realm) (global : Object) (w : World S) (σ : Entries),
    Live r a.site w → ∃ i t τ, Executed strict r a global w t σ τ i

variable {a : Program} {strict : Bool}

theorem verified (yes : check a = true) (strict : Bool) : Verified strict a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨listed,safe⟩,distinct⟩,_⟩,shown⟩ := yes
  intro S r global w σ live
  unfold exposed at shown
  cases hit : extract a.input with
  | none => rw [hit] at shown; cases shown
  | some pair =>
    obtain ⟨z,v⟩ := pair
    rw [hit] at shown
    have value : Gregorian.read v z a.field = some a.expected := of_decide_eq_true shown
    have data := converted hit
    obtain ⟨family,valid⟩ := data.spec
    obtain ⟨e,decl,target,pending,_⟩ := TopLevel.Constants.prepare
      (e := ⟨global,[]⟩) strict distinct (fun _ _ => rfl)
    obtain ⟨i,t,create,made⟩ := World.created w r.proto valid
    obtain ⟨f,init,prev,_,_⟩ := TemporalAccessor.bind (a := a) (rs := []) strict i pending distinct
    have ext := made.2.2.2.2.2.2
    exact ⟨i,t,add σ i z,TemporalGetter.member listed,Scalar.exact safe,Gregorian.supported,
      ⟨e,f,decl,pending,init,prev.trans target⟩,live.lookup strict a.input rfl,
      ⟨z,v,data,create,made,rfl,TemporalGregorian.hit ..,value⟩,
      obtained (live.later ext) σ made family value,fun _ _ h => keep σ z made h,ext⟩

theorem nonempty (ok : Verified strict a) :
    ∃ (r : Realm) (w : World Unit), ∃ i t τ, Live r a.site w ∧
      Executed strict r a {} w t (fun _ => none) τ i := by
  have live := TemporalAccessor.Example.live a.site
  obtain ⟨i,t,τ,run⟩ := ok Unit _ {} _ (fun _ => none) live
  exact ⟨_,_,i,t,τ,live,run⟩

end JsProof.Test262.TemporalGregorian
