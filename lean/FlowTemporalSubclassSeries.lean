import FlowTemporalSubclassTrial

/-!
Arbitrary lists of trials, with append at any boundary. The trace returns
identities in allocation order on one shared, growing heap.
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

def compile (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (b : Option Payload) : List Trial → Code S (List ObjectId)
  | [] => .done []
  | c::cs => (trial strict r p b c).bind fun i =>
      (compile strict r p b cs).bind fun ids => .done (i::ids)

def Series (strict : Bool) (r : TemporalSubclass.Realm) (p : TemporalSubclass.Program)
    (b : Option Payload) (cs : List Trial) (w : World S) (ids : List ObjectId) (t : World S) :=
  TemporalWorld.Trace (compile strict r p b cs) w ids t

theorem nil_iff : Series strict r p b [] w ids t ↔ ids = [] ∧ w = t := by
  rw [Series,compile,TemporalWorld.trace_iff,Flow.Runs.done_iff,eq_comm (a := ids)]

theorem cons_iff : Series strict r p b (c::cs) w ids t ↔
    ∃ i u tail, Step strict r p b c w i u ∧ Series strict r p b cs u tail t ∧ ids = i::tail := by
  rw [Series,compile,TemporalWorld.bind_iff]
  constructor
  · rintro ⟨i,u,step,rest⟩
    obtain ⟨tail,_,next,done⟩ := TemporalWorld.bind_iff.mp rest
    cases TemporalWorld.trace_iff.mp done
    exact ⟨i,u,tail,step,next,rfl⟩
  · rintro ⟨i,u,tail,step,next,rfl⟩
    exact ⟨i,u,step,TemporalWorld.bind_iff.mpr ⟨tail,t,next,TemporalWorld.trace_iff.mpr .done⟩⟩

theorem append : Series strict r p b (cs ++ ds) w ids t ↔
    ∃ left u right, Series strict r p b cs w left u ∧
      Series strict r p b ds u right t ∧ ids = left ++ right := by
  induction cs generalizing w ids with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun h => ⟨[],w,ids,nil_iff.mpr ⟨rfl,rfl⟩,h,rfl⟩
    · rintro ⟨_,_,_,first,next,rfl⟩
      obtain ⟨rfl,rfl⟩ := nil_iff.mp first
      exact next
  | cons c cs ih =>
    rw [List.cons_append,cons_iff]
    constructor
    · rintro ⟨i,u,_,step,tail,rfl⟩
      obtain ⟨left,v,right,one,two,rfl⟩ := ih.mp tail
      exact ⟨i::left,v,right,cons_iff.mpr ⟨_,_,_,step,one,rfl⟩,two,rfl⟩
    · rintro ⟨_,v,right,first,next,rfl⟩
      obtain ⟨i,u,left,step,one,rfl⟩ := cons_iff.mp first
      exact ⟨i,u,left ++ right,step,ih.mpr ⟨_,_,_,one,next,rfl⟩,rfl⟩

theorem series_iff (good : Computed p b y) :
    Series strict r p b cs w ids t ↔ Runs strict r p b y cs w t ids := by
  induction cs generalizing w ids with
  | nil =>
    rw [nil_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .nil
    · intro run
      cases run
      exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [cons_iff]
    constructor
    · rintro ⟨_,_,_,step,tail,rfl⟩
      obtain ⟨_,_,entry,out⟩ := (step_iff good).mp step
      exact .step entry out (ih.mp tail)
    · intro run
      cases run with
      | step entry out tail =>
        exact ⟨_,_,_,(step_iff good).mpr ⟨_,_,entry,out⟩,ih.mpr tail,rfl⟩

end JsProof.Test262.TemporalSubclassComposition
