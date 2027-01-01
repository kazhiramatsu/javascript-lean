import FlowTemporalSubclassPoison

/-!
An entire program derives the base and expected payload then performs
each trial. The machine input contains only a program, mode and realm.
The output contains the computed payload, all result identities and the
actual final heap.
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

def program (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program) :
    Code S (Option Payload × ResultValue × List ObjectId) :=
  (describe p).bind fun pair =>
    (compile strict r p pair.1 (trials p.request)).bind fun ids =>
      .done (pair.1,pair.2,ids)

def Executes (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (w : World S) (b : Option Payload) (y : ResultValue) (ids : List ObjectId) (t : World S) :=
  TemporalWorld.Trace (program strict r p) w (b,y,ids) t

theorem execution_iff :
    Executes strict r p w b y ids t ↔
      Computed p b y ∧ Runs strict r p b y (trials p.request) w t ids := by
  rw [Executes,program,TemporalWorld.bind_iff]
  constructor
  · rintro ⟨⟨base,answer⟩,_,read,tail⟩
    obtain ⟨good,rfl⟩ := described.mp read
    obtain ⟨_,_,ran,done⟩ := TemporalWorld.bind_iff.mp tail
    cases TemporalWorld.trace_iff.mp done
    exact ⟨good,(series_iff good).mp ran⟩
  · rintro ⟨good,run⟩
    exact ⟨(b,y),w,described.mpr ⟨good,rfl⟩,TemporalWorld.bind_iff.mpr
      ⟨ids,t,(series_iff good).mpr run,TemporalWorld.trace_iff.mpr .done⟩⟩

theorem evaluated :
    TemporalPlans.evaluate (program strict r p) w = some ((b,y,ids),t) ↔
    Computed p b y ∧ Runs strict r p b y (trials p.request) w t ids :=
  TemporalPlans.computed.symm.trans execution_iff

theorem canonical_result (shape : Separate p.request) (ok : check p = true)
    (live : Live r p.request w) (strict : Bool) :
    ∃ b y ids t, TemporalPlans.evaluate (program strict r p) w = some ((b,y,ids),t) ∧
      Executes strict r p w b y ids t ∧
      ∀ base answer js u, Computed p base answer ∧
        Runs strict r p base answer (trials p.request) w u js ↔
        (base,answer,js) = (b,y,ids) ∧ u = t := by
  obtain ⟨b,y,good⟩ := computed ok
  obtain ⟨t,ids,ran⟩ := run strict good shape (trials p.request) live
  have vm := execution_iff.mpr ⟨good,ran⟩
  refine ⟨b,y,ids,t,evaluated.mpr ⟨good,ran⟩,vm,?_⟩
  intro base answer js u
  constructor
  · intro earlier
    exact TemporalWorld.unique (execution_iff.mpr earlier) vm
  · rintro ⟨eq,rfl⟩
    cases eq
    exact ⟨good,ran⟩

end JsProof.Test262.TemporalSubclassComposition
