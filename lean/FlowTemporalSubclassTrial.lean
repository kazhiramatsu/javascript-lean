import FlowTemporalSubclassReturn

/-!
Each trial returns the identity allocated by actual execution. The model
of the helper starts its counter at c.count, which records how many times
its explicitly derived constructor ran during setup. Both the entry and
return checkpoints preserve this initial counter.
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

def trial (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (b : Option Payload) (c : Trial) : Code S ObjectId :=
  (beginTrial r p c b).bind fun self =>
    (finish strict r p c self).bind fun answer => .done answer.2

def Step (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (b : Option Payload) (c : Trial) (w : World S) (i : ObjectId) (t : World S) :=
  TemporalWorld.Trace (trial strict r p b c) w i t

theorem step_iff (good : Computed p b y) :
    Step strict r p b c w i t ↔
    ∃ z self, Entered w r p c b z self ∧ Returned strict r p c y z self i t := by
  rw [Step,TemporalWorld.trace_iff,trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨self,z,started,rest⟩
    have entry := (begin_iff good).mp started
    obtain ⟨⟨v,j⟩,_,result,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done
    have out := finish_iff.mp result
    cases answer_for entry good out
    exact ⟨z,self,entry,out⟩
  · rintro ⟨z,self,entry,out⟩
    exact ⟨self,z,(begin_iff good).mpr entry,Flow.Runs.bind_iff.mpr
      ⟨(y,i),t,finish_iff.mpr out,.done⟩⟩

def CountedTrial (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (b : Option Payload) (c : Trial) (w : World Nat) :=
  ∃ self z i t, TemporalWorld.Trace (beginTrial r p c b) w self z ∧ z.heap.extra = c.count ∧
    TemporalWorld.Trace (finish strict r p c self) z (i : ResultValue × ObjectId) t ∧
    t.heap.extra = c.count

theorem counted_iff (good : Computed p b y) {w : World Nat} :
    CountedTrial strict r p b c w ↔ Counted strict r p c b y w := by
  constructor
  · rintro ⟨self,z,⟨v,i⟩,t,started,initial,result,final⟩
    have entry := (begin_iff good).mp (TemporalWorld.trace_iff.mp started)
    have out := finish_iff.mp (TemporalWorld.trace_iff.mp result)
    cases answer_for entry good out
    exact ⟨z,self,i,t,entry,out,initial,final⟩
  · rintro ⟨z,self,i,t,entry,out,initial,final⟩
    exact ⟨self,z,(y,i),t,TemporalWorld.trace_iff.mpr ((begin_iff good).mpr entry),initial,
      TemporalWorld.trace_iff.mpr (finish_iff.mpr out),final⟩

theorem unchanged (good : Computed p b y) (step : Step strict r p b c w i t) :
    ∃ self z, TemporalWorld.Trace (beginTrial r p c b) w self z ∧
      TemporalWorld.Trace (finish strict r p c self) z (y,i) t ∧
      z.heap.extra = w.heap.extra ∧ t.heap.extra = z.heap.extra ∧
      w.extendsHeap t := by
  obtain ⟨z,self,entry,out⟩ := (step_iff good).mp step
  exact ⟨self,z,TemporalWorld.trace_iff.mpr ((begin_iff good).mpr entry),
    TemporalWorld.trace_iff.mpr (finish_iff.mpr out),entry.keeps.1,out.unchanged,
    World.append entry.keeps out.result.sameState.2⟩

end JsProof.Test262.TemporalSubclassComposition
