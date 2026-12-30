import Test262TemporalInlineOptionsParents

/-!
Search both prototype chains with the real Get relation and an arbitrary
call handler. Every read returns undefined and leaves the heap unchanged.
The requested key order depends on the operation and the receiving family.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)
open Options (Field)
open GeneratorMeta (key str)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

def requested (s : Subject) : List Field :=
  match s with
  | .compare => [.relativeTo]
  | .member _ .toZonedDateTime => [.disambiguation]
  | .member x .withFields => Constrain.keys (decide (x.family = .zonedDateTime))
  | .factory f => Constrain.keys (decide (f = .zonedDateTime))
  | _ => [.overflow]

def Read (w : World S) (k : ObjectId) (field : Field) :=
  ∀ call, Get call w.heap k (key field.name) (.object k) 3 (.normal .undef,w.heap)

theorem read (parents : Parents r func t) (node : t.heap.node k = some (object r func form))
    (field : Field) : Read t k field := by
  intro call
  obtain ⟨o,base,last,clean⟩ := parents.base
  unfold object at node
  split at node
  · obtain ⟨p,mid,next,missing⟩ := parents.arrow
    exact ⟨_,Search.parent node (unrelated func field) rfl
      (Search.parent mid (missing field) next (Search.missing base (clean field) last)),
      Objects.Read.absent⟩
  · exact ⟨_,Search.parent node rfl rfl (Search.missing base (clean field) last),
      Objects.Read.absent⟩

inductive Reads (w : World S) (k : ObjectId) : List Field → Prop where
  | done : Reads w k []
  | step {field : Field} {rest : List Field} :
      Read w k field → Reads w k rest → Reads w k (field::rest)

theorem readAll (parents : Parents r func t) (node : t.heap.node k = some (object r func form))
    (fields : List Field) : Reads t k fields := by
  induction fields with
  | nil => exact .done
  | cons field _ ih => exact .step (read parents node field) ih

structure Settings (w : World S) (k : ObjectId) (s : Subject) : Prop where
  passed : Options.parameter .optional (.object k) = .normal (.object k)
  reads : Reads w k (requested s)
  overflow : Field.overflow ∈ requested s → Constrain.overflow .undef = some (ascii "constrain")

theorem settingsRead (s : Subject) (obj : Supplied r func form w k t)
    (parents : Parents r func w) (e : t.extendsHeap u) : Settings u k s :=
  ⟨rfl,readAll (parents.keep (World.append obj.kept e)) (e.2 _ _ obj.own).1 _,fun _ => rfl⟩

end JsProof.Test262.TemporalInlineOptions
