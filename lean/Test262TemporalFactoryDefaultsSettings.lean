import Test262TemporalFactoryDefaultsCheck

/-!
The three argument forms yield distinct objects. An own undefined data property stops lookup immediately. A missing property continues into Object.prototype and, for an arrow, through Function.prototype. Resolve the complete ordered list for zoned inputs.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}

open TemporalInlineOptions (Read Reads Settings)
open Options (Field)
variable {form : Form}

def explicit (r : Realm) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "overflow") (.data .undef true true true)

def options (r : Realm) (func : ObjectId) (form : Form) : Object :=
  if form = .literal then explicit r else TemporalInlineOptions.object r func form

theorem readExplicit (parents : Parents r func w) (own : w.heap.node k = some (explicit r))
    (field : Field) : Read w k field := by
  intro call
  by_cases hit : key field.name = key "overflow"
  · rw [hit]
    exact ⟨_,Search.own own (Object.own_put _ _ _),Objects.Read.data⟩
  · obtain ⟨o,base,last,missing⟩ := parents.base
    have none : (explicit r).own (key field.name) = .none := by
      rw [explicit,Object.own_put_other _ hit]
      rfl
    exact ⟨_,Search.parent own none rfl (Search.missing base (missing field) last),
      Objects.Read.absent⟩

theorem reads (parents : Parents r func w) (own : w.heap.node k = some (options r func form))
    (fields : List Field) : Reads w k fields := by
  unfold options at own
  split at own
  · induction fields with
    | nil => exact .done
    | cons a _ ih => exact .step (readExplicit parents own a) ih
  · exact TemporalInlineOptions.readAll parents own fields

structure Allocated (r : Realm) (func : ObjectId) (form : Form)
    (w : World S) (k : ObjectId) (t : World S) : Prop where
  allowed : permitted form
  vacant : w.heap.node k = none
  id : k = w.heap.nodes.length
  exact : t = w.push (options r func form) none
  installed : t.heap.node k = some (options r func form)
  ordinary : t.internal k = none
  preserved : w.extendsHeap t

theorem allocate (parents : Parents r func w) (formOK : permitted form) (f : Family) :
    ∃ k t, Allocated r func form w k t ∧ Settings t k (.factory f) := by
  obtain ⟨fresh,own,slots,ext⟩ := World.push_state w (options r func form) none
  exact ⟨_,_,⟨formOK,fresh,rfl,rfl,own,slots,ext⟩,
    ⟨rfl,reads (parents.keep ext) own _,fun _ => rfl⟩⟩

end JsProof.Test262.TemporalFactoryDefaults
