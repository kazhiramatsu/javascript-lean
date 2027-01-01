import FlowTemporalWithCall

/-!
The normal continuation creates a result with a fresh identity,
then runs the reference-day, projection and clock checks. An abrupt
completion allocates the selected exception and reads its constructor
in the calling realm. No expectation is passed to date arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

open TemporalBoundaryComposition (observe observe_iff)
open TemporalTypes (Fault errors)
variable {fault : Fault} {rest : Plan S}

def publish (r : TemporalMerge.Realm) (p : Params) (id : ObjectId) (v : DateValue) (j : ObjectId)
    (rest : Plan S) : Plan S :=
  seq (install r.prototype p v j) <|
    before (fun _ _ => id ≠ j) <|
      before (fun t b => At r p v t b j) rest

theorem publish_iff :
    Pass (publish r p id v j rest) w a t b ↔
    ∃ u, w.create r.prototype (v.payload p.kind) = some (j,u) ∧
      World.Created w r.prototype (v.payload p.kind) j u ∧ id ≠ j ∧
      At r p v u (put a j p.system) j ∧ Pass rest u (put a j p.system) t b := by
  rw [publish,seq_iff]
  constructor
  · rintro ⟨u,l,made,later⟩
    obtain ⟨invoke,new,rfl⟩ := install_iff.mp made
    rw [before_iff,before_iff] at later
    exact ⟨u,invoke,new,later⟩
  · rintro ⟨u,invoke,new,diff,fresh,tail⟩
    exact ⟨u,_,install_iff.mpr ⟨invoke,new,rfl⟩,before_iff.mpr ⟨diff,before_iff.mpr ⟨fresh,tail⟩⟩⟩

def normal (r : TemporalMerge.Realm) (p : Params) (id : ObjectId) (v : DateValue)
    (exp : TemporalMerge.Expected) : Plan S :=
  choose fun j => publish r p id v j (observe p exp v)

theorem normal_iff :
    Pass (normal r p id v exp) w a t b ↔
    ∃ j, w.create r.prototype (v.payload p.kind) = some (j,t) ∧
      World.Created w r.prototype (v.payload p.kind) j t ∧ id ≠ j ∧
      At r p v t b j ∧ TemporalMerge.Observed exp p v ∧ b = put a j p.system := by
  rw [normal,choose_iff]
  refine exists_congr fun j => ?_
  rw [publish_iff]
  constructor
  · rintro ⟨u,invoke,new,diff,fresh,ran⟩
    obtain ⟨ok,rfl,rfl⟩ := observe_iff.mp ran
    exact ⟨invoke,new,diff,fresh,ok,rfl⟩
  · rintro ⟨invoke,new,diff,fresh,ok,rfl⟩
    exact ⟨_,invoke,new,diff,fresh,observe_iff.mpr ⟨ok,rfl,rfl⟩⟩

def thrown (r : TemporalMerge.Realm) (fault : Fault) : Plan S :=
  expect (TemporalInvalidComposition.catchRange (errors r.base r.typeError fault)) ()

theorem thrown_iff :
    Pass (thrown r fault) w a t b ↔ TemporalTypes.Caught r.base r.typeError w t fault ∧ b = a :=
  expect_iff.trans (and_congr TemporalInvalidComposition.catch_iff Iff.rfl)

theorem error_image (ok : Pass (thrown r fault) w a t b) :
    t = w.push (TemporalInvalid.rangeObject (errors r.base r.typeError fault)) none ∧ b = a := by
  obtain ⟨⟨_,raised,_⟩,eq⟩ := thrown_iff.mp ok
  exact ⟨(Prod.mk.inj raised).2.symm,eq⟩

end JsProof.Test262.TemporalWith
