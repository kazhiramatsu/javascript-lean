import FlowTemporalDenseCheck

/-!
Build an exact field bag from a source. Each requested read is checked
against the resulting receiver. Creating the date payload also installs
its own calendar without disturbing unrelated entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

open Objects.Temporal.Civil
open TemporalMerge (Source put)
variable {base : TemporalInvalid.Realm} {f : Source} {p : TemporalMerge.Params} {x : DateValue}
  {proto : Family → ObjectId}

def prepare (r : TemporalInvalid.Realm) (f : Source) (i : ObjectId) : Program S :=
  after (expect (TemporalFields.build r (TemporalMerge.bag f)) i) fun u _ =>
    ∀ k : TemporalTypes.Part, TemporalWorld.Trace
      (TemporalWorld.checkAt 2 i k.key (TemporalTypes.readValue (f k))) u () u

theorem prepare_iff : Pass (prepare base f i) w a t b ↔ TemporalMerge.Prepared base w f i t ∧ b = a := by
  rw [prepare,after_iff,expect_iff,TemporalFields.build_iff]
  constructor
  · rintro ⟨⟨made,eq⟩,reads⟩
    obtain ⟨kept,stored⟩ := TemporalFields.retained made
    exact ⟨⟨made,stored,fun k =>
      (TemporalWorld.checkAt_iff.mp (TemporalWorld.trace_iff.mp (reads k))).1,kept⟩,eq⟩
  · rintro ⟨h,eq⟩
    exact ⟨⟨h.made,eq⟩,fun k => TemporalWorld.trace_iff.mpr
      (TemporalWorld.checkAt_iff.mpr ⟨h.get k,rfl⟩)⟩

def install (proto : Family → ObjectId) (p : TemporalMerge.Params) (x : DateValue)
    (i : ObjectId) : Program S :=
  seq (expect (TemporalFields.create proto (x.payload p.kind)) i)
    (update fun w a => (w,put a i p.system))

theorem install_iff : Pass (install proto p x i) w a t b ↔
    w.create proto (x.payload p.kind) = some (i,t) ∧
    World.Created w proto (x.payload p.kind) i t ∧ b = put a i p.system := by
  rw [install,seq_iff]
  constructor
  · rintro ⟨m,h,alloc,edit⟩
    obtain ⟨new,rfl⟩ := expect_iff.mp alloc
    obtain ⟨made,created⟩ := TemporalFields.create_iff.mp new
    have pair := update_iff.mp edit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨made,created,rfl⟩
  · rintro ⟨made,created,rfl⟩
    exact ⟨t,_,expect_iff.mpr ⟨TemporalFields.create_iff.mpr ⟨made,created⟩,rfl⟩,update_iff.mpr rfl⟩

end JsProof.Test262.TemporalDense
