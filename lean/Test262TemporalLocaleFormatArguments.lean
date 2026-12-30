import Test262TemporalLocaleFormatRealm
import Test262TemporalTypesArray

/-!
An empty locale array has its own observed length. It normalizes to
the same language request as undefined. Explicit, omitted and empty
option objects can agree even when the argument vectors differ.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

def Bag.args (id : ObjectId) : Bag → List V
  | .absent => []
  | .missing => [.undef]
  | _ => [.object id]

def LocaleArg.args (id : ObjectId) : LocaleArg → List V
  | .absent => []
  | .missing => [.undef]
  | .emptyArray => [.object id]
  | .en => [text (ascii "en")]
  | .enGregory => [text (ascii "en-u-ca-gregory")]

def LocaleReady (r : Realm) (w : World S) (i : ObjectId) (t : World S) : LocaleArg → Prop
  | .emptyArray => TemporalTypes.Literal r w [] i t ∧ Reads t.heap i lengthKey
      (.primitive (.number (.ofNat 0)))
  | _ => i = 0 ∧ t = w

theorem locale (r : Realm) (w : World S) (arg : LocaleArg) :
    ∃ i t, LocaleReady r w i t arg ∧ w.extendsHeap t := by
  cases arg with
  | emptyArray =>
    obtain ⟨i,t,literal,items,ext⟩ :=
      TemporalTypes.literal (vs := []) r w (by decide)
    exact ⟨i,t,⟨literal,(items.2 t (World.unchanged _)).1⟩,ext⟩
  | _ => exact ⟨0,w,⟨rfl,rfl⟩,World.unchanged w⟩

def Prepare (r : Realm) (w : World S) (loc : LocaleArg) (b : Bag) (args : List V) (t : World S) :=
  ∃ i m j, LocaleReady r w i m loc ∧ m.heap.node j = none ∧ j = m.heap.nodes.length ∧
    t = m.push (b.object r) none ∧ args = loc.args i ++ b.args j ∧ ReadsOptions t j b

theorem prepare (ready : Live r f w) (loc : LocaleArg) (b : Bag) :
    ∃ args t, Prepare r w loc b args t ∧ w.extendsHeap t := by
  obtain ⟨i,m,value,ext⟩ := locale r w loc
  obtain ⟨fresh,node,_,next⟩ := World.push_state m (b.object r) none
  have all := World.append ext next
  exact ⟨_,_,⟨i,m,_,value,fresh,rfl,rfl,rfl,reads (ready.keep all) node⟩,all⟩

def Reference (r : Realm) (e : Expected) (w t : World S) :=
  match e with
  | .typed => t = w
  | .reference ref => ∃ args, Prepare r w ref.locale ref.bag args t

theorem reference (ready : Live r f w) (e : Expected) :
    ∃ t, Reference r e w t ∧ w.extendsHeap t := by
  cases e with
  | typed => exact ⟨w,rfl,World.unchanged w⟩
  | reference ref =>
    obtain ⟨args,t,prep,ext⟩ := prepare ready ref.locale ref.bag
    exact ⟨t,⟨args,prep⟩,ext⟩

end JsProof.Test262.TemporalLocaleFormat
