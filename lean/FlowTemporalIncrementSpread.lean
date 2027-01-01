import FlowTemporalIncrementDefine

/-!
Decompose object spread into OwnPropertyKeys and two successive
descriptor, Get and CreateDataProperty steps. The second key is
accessed on the heap after the first write. Neither the source
object nor a reconstructed result heap is supplied to the VM.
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


def keys (i : ObjectId) : Code S Unit :=
  .read fun w =>
    match w.heap.node i with
    | none => .blocked "missing options spread source"
    | some o => ensure (decide (o.ownKeys = [fieldKey .smallestUnit,fieldKey .relativeTo]))

def property (i : ObjectId) (field : Options.Field) : Code S Unit :=
  .read fun w =>
    match w.heap.node i with
    | none => .blocked "missing options spread source"
    | some o =>
      match o.own (fieldKey field) with
      | some (.data _ _ true _) => .done ()
      | _ => .blocked "invalid options descriptor"

def move (i j : ObjectId) (field : Options.Field) : Code S Unit :=
  seq (property i field) <| .read fun w =>
    (TemporalWorld.lookup w.heap.nodes.length i (fieldKey field)).bind fun value => define j field value

theorem move_ok {o : Object} (node : w.heap.node i = some o)
    (own : o.own (fieldKey f) = some (.fresh v)) (put : Defines w j f v t) :
    Runs sys (move i j f) w () t := by
  refine seq_iff.mpr ⟨w,?_,?_⟩
  · rw [property,Runs.read_iff,node]
    dsimp only
    rw [own]
    exact .done
  · rw [Runs.read_iff]
    exact Runs.bind_iff.mpr ⟨v,w,TemporalWorld.lookup_iff.mpr
      ⟨fun call => readOwn call node own,rfl⟩,define_iff.mpr put⟩

def spread (i j : ObjectId) : Code S Unit :=
  seq (keys i) (seq (move i j .smallestUnit) (move i j .relativeTo))

theorem spread_ok (src : w.heap.node i = some (shared r s d))
    (dst : w.heap.node j = some (plain r)) (ne : i ≠ j) :
    Runs sys (spread i j) w () (copied r w j s d) := by
  let middle := replace w j (small r s)
  have kept : middle.heap.node i = some (shared r s d) := define_other src ne _
  have next : middle.heap.node j = some (small r s) := define_at dst _
  refine seq_iff.mpr ⟨w,?_,seq_iff.mpr ⟨middle,?_,?_⟩⟩
  · rw [keys,Runs.read_iff,src]
    exact ensure_iff.mpr ⟨decide_eq_true (shared_order r s d),rfl⟩
  · exact move_ok (v:=.primitive (.text s)) src rfl (TemporalIncrement.define dst rfl rfl _)
  · exact move_ok (v:=.object d) kept rfl (TemporalIncrement.define next rfl rfl _)

end JsProof.Test262.TemporalIncrementComposition
