import Test262TemporalRoundUnitsName

/-!
An explicit object exists before the brand check. A string argument
takes the opposite route. After the brand check the builtin creates a
null-prototype object. Its missing option reads hold on every heap
without any restriction on Object.prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)

def option (x : Text) : Bag := .literal [(.smallestUnit,.primitive (.text x))]

def bare (x : Text) : Object :=
  ({} : Object).put (fieldKey .smallestUnit)
    (TemporalPrecision.prop (.primitive (.text x)))

structure Reads (w : World S) (j : ObjectId) (x : Text) : Prop where
  increment : Seen w j (option x) .roundingIncrement
  mode : Seen w j (option x) .roundingMode
  unit : Seen w j (option x) .smallestUnit
  defaults : (option x).lookup .roundingIncrement = .undef ∧
    (option x).lookup .roundingMode = .undef ∧
    (option x).lookup .smallestUnit = .primitive (.text x)

variable {S : Type} {r : Realm} {p : Point} {i j k fn : ObjectId} {x : Text}
  {w t z : World S} {y : Payload} {strict : Bool} {u : Measure}

theorem literal (h : Pristine r fn w) (node : w.heap.node j = some ((option x).object r fn)) :
    Reads w j x := by
  have seen := TemporalPrecision.visible h node
  exact ⟨seen _,seen _,seen _,rfl,rfl,rfl⟩

theorem isolated (node : w.heap.node j = some (bare x)) : Reads w j x := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · intro calls
    exact ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
  · intro calls
    exact ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
  · intro calls
    exact ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩

structure Added (w : World S) (obj : Object) (j : ObjectId) (t : World S) : Prop where
  fresh : w.heap.node j = none
  setup : j = w.heap.nodes.length ∧ t = w.push obj none
  held : t.heap.node j = some obj
  plain : t.internal j = none

inductive Argument (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId) (x : Text)
    (w : World S) : Bool → ObjectId → World S → Prop where
  | literal {j : ObjectId} {t : World S} : Added w ((option x).object r fn) j t →
      Enters p.site t i [.object j] → Argument r fn p i x w false j t
  | shorthand {j : ObjectId} {t : World S} : Enters p.site w i [.primitive (.text x)] →
      Added w (bare x) j t → Argument r fn p i x w true j t

theorem prepare (short : Bool) (clean : Pristine r fn w) (h : Held r w p i) (x : Text) :
    ∃ j t, Argument r fn p i x w short j t ∧ Reads t j x ∧ w.extendsHeap t := by
  cases short with
  | false =>
    obtain ⟨fresh,node,blank,ext⟩ := World.push_state w ((option x).object r fn) none
    exact ⟨_,_,.literal ⟨fresh,⟨rfl,rfl⟩,node,blank⟩
      (TemporalInvalid.enters (h.more ext).ready _),literal (clean.more ext) node,ext⟩
  | true =>
    obtain ⟨fresh,node,blank,ext⟩ := World.push_state w (bare x) none
    exact ⟨_,_,.shorthand (TemporalInvalid.enters h.ready _)
      ⟨fresh,⟨rfl,rfl⟩,node,blank⟩,isolated node,ext⟩

end JsProof.Test262.TemporalRoundUnits
