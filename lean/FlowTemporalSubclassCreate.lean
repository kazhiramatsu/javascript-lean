import FlowTemporalSubclassEnter

/-!
After intrinsic allocation, inspect the actual immediate prototype and walk
the chain for membership. Neither operation reads a constructor attribute.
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

def parentCheck (r : TemporalSubclass.Realm) (i : ObjectId) : Code S Unit :=
  .read fun t =>
    seq (ensure (decide (((t.heap.node i).map fun o => Prototypes.encode o.prototype) =
      some (.object r.parent)))) <|
      ensure (decide (Lineage.contains t.heap i r.parent = some true))

theorem parent_iff :
    Flow.Runs sys (parentCheck r i) w () t ↔
      Lineage.direct w.heap i = some (.normal (.object r.parent),w.heap) ∧
      Lineage.contains w.heap i r.parent = some true ∧ w = t := by
  rw [parentCheck,Flow.Runs.read_iff,test_step,decide_eq_true_eq,ensure_iff,decide_eq_true_eq]
  refine and_congr_left' ?_
  constructor
  · intro h
    cases hit : w.heap.node i with
    | none => rw [hit] at h; cases h
    | some o =>
      rw [hit] at h
      rw [← Option.some.inj h]
      exact Lineage.direct_iff.mpr ⟨o,hit,rfl⟩
  · intro h
    obtain ⟨o,node,eq⟩ := Lineage.direct_iff.mp h
    rw [node]
    exact congrArg some (Completion.normal.inj (Prod.mk.inj eq).1).symm

def construct (r : TemporalSubclass.Realm) (y : ResultValue) : Code S ObjectId :=
  (TemporalFields.create (fun _ => r.parent) y.payload).bind fun i =>
    seq (parentCheck r i) (.done i)

theorem construct_iff :
    Flow.Runs sys (construct r y) z i t ↔ Allocated r y z i t := by
  rw [construct,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,created,tail⟩
    obtain ⟨hit,good⟩ := TemporalFields.create_iff.mp created
    obtain ⟨_,test,done⟩ := seq_iff.mp tail
    obtain ⟨direct,contains,rfl⟩ := parent_iff.mp test
    cases done
    exact ⟨hit,good,direct,contains,(Lineage.contains_iff contains).mp rfl⟩
  · intro made
    exact ⟨i,t,TemporalFields.create_iff.mpr ⟨made.creates,made.createdObject⟩,
      seq_iff.mpr ⟨_,parent_iff.mpr ⟨made.prototype,made.inherits,rfl⟩,.done⟩⟩

theorem allocation (ok : create r y z = some (i,t)) : Allocated r y z i t := by
  have valid : y.payload.valid = true := by
    rw [create,World.create] at ok
    split at ok
    · assumption
    · cases ok
  obtain ⟨j,u,proof⟩ := allocate r z valid
  cases Option.some.inj (proof.creates.symm.trans ok)
  exact proof

end JsProof.Test262.TemporalSubclassComposition
