import FlowTemporalSubclassPrepare

/-!
Derive all setup facts, including entry slot contents, from the heap
constructed by the VM. The computed input is a pure consequence of the
request. It contains no method resolution or trial-specific fixture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

def beginTrial (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (c : Trial) (b : Option Payload) : Code S V :=
  .read fun w =>
    (prepare r c b).bind fun self =>
      seq (resolve r p.request c (names w) b self) (.done self)

theorem opened :
    Flow.Runs sys (beginTrial r p c b) w self t ↔
      ∃ z, start w r c b = (z,self) ∧
      Flow.Runs sys (resolve r p.request c (names w) b self) z () t := by
  rw [beginTrial,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,z,made,tail⟩
    obtain ⟨_,seen,done⟩ := seq_iff.mp tail
    cases done
    exact ⟨z,prepare_iff.mp made,seen⟩
  · rintro ⟨z,eq,seen⟩
    exact ⟨self,z,prepare_iff.mpr eq,seq_iff.mpr ⟨t,seen,.done⟩⟩

theorem begin_iff (good : Computed p b y) :
    Flow.Runs sys (beginTrial r p c b) w self t ↔ Entered w r p c b t self := by
  rw [opened]
  constructor
  · rintro ⟨z,started,resolved⟩
    have scaffold := (scaffolded w r c).1
    cases hit : p.request.init with
    | none =>
      obtain rfl := good.static hit
      obtain ⟨read,rfl⟩ := static_method.mp resolved
      refine ⟨started,?_,⟨hit,read⟩,staticReceiver _ hit _ _⟩
      cases started
      exact scaffold
    | some xs =>
      obtain ⟨x,rfl,valid⟩ := good.instanceData hit
      obtain ⟨installed,rfl⟩ := instance_start started
      obtain ⟨read,rfl⟩ := instance_method.mp resolved
      have present : p.request.init.isSome = true := by rw [hit];rfl
      exact ⟨started,World.append scaffold installed.before,
        ⟨xs,_,hit,valid,rfl,installed,read⟩,instanceReceiver present installed.data valid.2.2.1⟩
  · intro h
    refine ⟨t,h.endState,?_⟩
    have reached := h.resolve
    cases b with
    | none => exact static_method.mpr ⟨reached.2,rfl⟩
    | some x =>
      obtain ⟨_,_,_,_,rfl,_,read⟩ := reached
      exact instance_method.mpr ⟨read,rfl⟩

theorem entry_unique (first : Entered w r p c b z self)
    {other : V} (second : Entered w r p c b t other) :
    z = t ∧ self = other := Prod.mk.inj (first.endState.symm.trans second.endState)

end JsProof.Test262.TemporalSubclassComposition
