import FlowTemporalWithMerge
import FlowTemporalWithMaterialize
import Test262TemporalChain

/-!
Object.entries for the closed one-key and two-key table grammar.
Snapshot the ordinary own keys. Before allocating each pair, find the
own enumerable descriptor and read the property on the current heap.
The earlier pair is already allocated when looking up the second value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (dense)
open Values (Text)
variable {label : Text} {keys : List Key} {o : Object} {rest : Plan S}

def snapshot (i : ObjectId) (keys : List Key) (rest : Plan S) : Plan S :=
  before (fun w _ => (w.heap.node i).map Object.ownKeys = some keys) rest

theorem snapshot_iff (node : w.heap.node i = some o) :
    Pass (snapshot i keys rest) w a t b ↔ o.ownKeys = keys ∧ Pass rest w a t b := by
  rw [snapshot,before_iff,node,Option.map_some,Option.some.injEq]

def pair (r : TemporalMerge.Realm) (label : Text) (ref : ObjectId) :=
  dense r (Enumerate.item label (.object ref))

def entry (r : TemporalMerge.Realm) (i : ObjectId) (label : Text) (ref : ObjectId) : Plan S :=
  capture fun w _ =>
    before (fun u _ => (u.heap.node i).bind (fun o => o.own (.string label)) =
      some (.fresh (.object ref))) <|
    probe i (.string label) (.object ref) <|
      push (pair r label ref) w.heap.nodes.length

theorem entry_iff (node : w.heap.node i = some o) :
    Pass (entry r i label ref) w a t b ↔
      o.own (.string label) = some (.fresh (.object ref)) ∧
      t = w.push (pair r label ref) none ∧ b = a := by
  rw [entry,capture_iff,before_iff,node,Option.bind_some,probe_iff,push_iff]
  constructor
  · rintro ⟨own,_,_,eq⟩
    exact ⟨own,eq⟩
  · rintro ⟨own,eq⟩
    exact ⟨own,fun call => ⟨_,.own node own,.data⟩,rfl,eq⟩

def list (r : TemporalMerge.Realm) (vs : List V) (exactSlots : Bool) : Plan S :=
  capture fun w _ =>
    let allocate := fun u : World S => Enumerate.create (TemporalChain.factory r) u.heap vs
    if exactSlots then perform allocate none w.heap.nodes.length
    else recorded allocate w.heap.nodes.length

theorem list_iff {vs : List V}
    (created : Enumerate.create (TemporalChain.factory r) w.heap vs =
      some (w.heap.nodes.length,(w.push (dense r vs) none).heap)) :
    Pass (list r vs false) w a t b ↔
      t.heap = (w.push (dense r vs) none).heap ∧ b = a := by
  rw [list,capture_iff]
  dsimp only
  rw [ite_eq_right Bool.false_ne_true,recorded_iff,created]
  exact and_congr ⟨fun h => (Prod.mk.inj (Option.some.inj h)).2.symm,
    fun h => by rw [h]⟩ Iff.rfl

theorem list_result {vs : List V}
    (created : Enumerate.create (TemporalChain.factory r) w.heap vs =
      some (w.heap.nodes.length,(w.push (dense r vs) none).heap)) :
    Pass (list r vs true) w a t b ↔
      t = w.push (dense r vs) none ∧ b = a := by
  rw [list,capture_iff]
  dsimp only
  rw [ite_eq_left rfl,perform_iff,created]
  constructor
  · rintro ⟨eq,stored,rfl⟩
    rw [← (Prod.mk.inj (Option.some.inj eq)).2] at stored
    exact ⟨stored,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.TemporalChainComposition
