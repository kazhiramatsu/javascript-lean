import Test262TemporalIncrement
import FlowTemporalInvalidBinding
import FlowTemporalLookup

/-!
A literal starts with a fresh ordinary object. Each successful
CreateDataProperty feeds the resulting heap to the next operation
without changing the internal slots or symbol supply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


def fresh (r : Realm) : Code S ObjectId :=
  .read fun w => .write (w.push (plain r) none) (.done w.heap.nodes.length)

theorem fresh_iff : Runs sys (fresh r) w i t ↔
    w.heap.node i = none ∧ i = w.heap.nodes.length ∧ t = w.push (plain r) none := by
  rw [fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨by rw [← a];exact (World.push_state w (plain r) none).1,a.symm,b.symm⟩,
    fun ⟨_,a,b⟩ => ⟨a.symm,b.symm⟩⟩

def define (i : ObjectId) (field : Options.Field) (v : Objects.Value) : Code S Unit :=
  .action (fun w => do
    let (.normal true,heap) ← Copy.create w.heap i (fieldKey field) v | none
    return ((),{w with heap := heap})) "Temporal option definition failed"

theorem define_iff : Runs sys (define i f v) w () t ↔ Defines w i f v t := by
  rw [define,Runs.action_iff]
  constructor
  · intro ok
    cases call : Copy.create w.heap i (fieldKey f) v with
    | none => rw [call] at ok;cases ok
    | some pair =>
      rw [call] at ok
      obtain ⟨out,heap⟩ := pair
      cases out <;> try cases ok
      rename_i b
      cases b <;> cases ok
      exact ⟨call,rfl,rfl⟩
  · rintro ⟨made,count,slots⟩
    rw [made]
    cases t
    dsimp only at count slots
    cases count
    cases slots
    rfl

theorem define_unique (one : Defines w i f v t) (two : Defines w i f v u) : t = u :=
  (deterministic ((define_iff (sys:=TemporalWorld.system)).mpr one) (define_iff.mpr two)).2

theorem test {first : Code S Unit} {next : Code S A} {P : World S → Prop} {out : A}
    (read : ∀ {w t}, Runs sys first w () t ↔ P w ∧ w = t) :
    Runs sys (seq first next) w out t ↔ P w ∧ Runs sys next w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨yes,rfl⟩ := read.mp got
    exact ⟨yes,tail⟩
  · exact fun ⟨yes,tail⟩ => ⟨_,read.mpr ⟨yes,rfl⟩,tail⟩

end JsProof.Test262.TemporalIncrementComposition
