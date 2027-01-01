import FlowTemporalSubclassRequest

/-!
Reserve a symbol pair, allocate the sample object and auxiliary callable,
and put the selected species descriptor on a fresh holder. The VM returns
the actual identities fixed by the entry state.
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

open TemporalWorld (allocate_iff)

def place (o : Object) : Code S Unit :=
  (TemporalWorld.allocate o).bind fun _ => .done ()

theorem place_iff {o : Object} :
    Flow.Runs sys (place o) w () t ↔ w.push o none = t := by
  rw [place,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,alloc,done⟩
    cases done
    exact (allocate_iff.mp alloc).2
  · rintro rfl
    exact ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩

def seed (r : TemporalSubclass.Realm) (c : Trial) : Code S Names :=
  .read fun w =>
    .write (reserve w) <|
      seq (place {}) <|
        seq (place (objectFn r c)) <|
          seq (place (c.species (names w).id (names w).fn (names w).sym)) <|
            .done (names w)

theorem seed_iff {a : Names} :
    Flow.Runs sys (seed r c) w a t ↔ names w = a ∧ scaffold w r c = t := by
  rw [seed,Flow.Runs.read_iff,Flow.Runs.write_iff,seq_iff]
  constructor
  · rintro ⟨_,one,rest⟩
    obtain rfl := place_iff.mp one
    obtain ⟨_,two,tail⟩ := seq_iff.mp rest
    obtain rfl := place_iff.mp two
    obtain ⟨_,three,done⟩ := seq_iff.mp tail
    obtain rfl := place_iff.mp three
    cases done
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,place_iff.mpr rfl,seq_iff.mpr ⟨_,place_iff.mpr rfl,
      seq_iff.mpr ⟨_,place_iff.mpr rfl,.done⟩⟩⟩

theorem placed {a : Names} (run : TemporalWorld.Trace (seed r c) w a t) :
    w.extendsHeap t ∧ t.heap.node a.id = some {} ∧
    t.heap.node a.fn = some (objectFn r c) ∧ t.heap.node a.box = some (c.species a.id a.fn a.sym) := by
  obtain ⟨rfl,rfl⟩ := seed_iff.mp (TemporalWorld.trace_iff.mp run)
  exact scaffolded w r c

def instancePlan (r : TemporalSubclass.Realm) (c : Trial) (d : Descriptor)
    (x : Payload) : Code S V :=
  (TemporalWorld.allocate (c.parent r d)).bind fun parent =>
    (TemporalWorld.allocate (c.self r parent d) (some x)).bind fun receiver =>
      .done (.object receiver)

theorem instance_iff {d : Descriptor} :
    Flow.Runs sys (instancePlan r c d x) w self t ↔
      self = .object (decorate w r c d).heap.nodes.length ∧ install w r c d x = t := by
  rw [instancePlan,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,parent,tail⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp parent
    obtain ⟨_,_,receiver,done⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp receiver
    cases done
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩⟩

end JsProof.Test262.TemporalSubclassComposition
