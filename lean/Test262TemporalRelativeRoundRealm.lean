import Test262TemporalRelativeRoundCase

/-!
Both methods use the original receiver. Negation checks the duration
brand and reads its slots before allocating a distinct duration. The
PlainDate and Duration constructors have separate prototypes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}
open TemporalPrecision (Pristine Bag)
open TemporalInvalid.Example (box)

structure Home (r : Realm) (fn g : ObjectId) (w : World S) : Prop where
  live : Live r site w
  clean : Pristine r fn w
  method : ValueSlot w.heap (r.prototype .duration) "negated" g
  ctor : ∃ k, ValueSlot w.heap r.root "PlainDate" k ∧ PrototypeSlot w.heap k (r.prototype .date) ∧
    r.calls k = true
  callable : r.calls r.ctor = true ∧ r.calls g = true

theorem Home.keep (h : Home r fn g w) (ext : w.extendsHeap z) : Home r fn g z := by
  obtain ⟨k,slot,proto,call⟩ := h.ctor
  exact ⟨h.live.preserved ext,h.clean.more ext,TemporalBrand.keeps ext h.method,
    ⟨k,TemporalBrand.keeps ext slot,TemporalBrand.keeps ext proto,call⟩,h.callable⟩

def exampleRealm : Realm :=
  ⟨⟨0,1,2,3,fun f => if f = .date then 9 else 4,5,
     fun i => i == 3 || i == 5 || i == 7 || i == 8 || i == 10⟩,6,7⟩

def exampleWorld : World Unit :=
  let root := (box "PlainDate" 8).put (key "Duration") (.data (.object 3) true false true)
  let methods := (box "negated" 10).put (key "round") (.data (.object 5) true false true)
  ⟨⟨[root,{}, {},TemporalBuiltin.Example.owner 4,methods,{},box "constructor" 7,{},
    TemporalBuiltin.Example.owner 9,{},{},{prototype := some 1}],()⟩,fun _ => none,0⟩

theorem here : Home exampleRealm 11 10 exampleWorld :=
  ⟨⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
    ⟨_,rfl,rfl⟩,⟨8,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

def date (a : Date) : Point := ⟨.date a,0⟩
def duration (d : Duration) : Point := ⟨.duration d,0⟩

structure Negated (strict : Bool) (r : Realm) (g : ObjectId) (w : World S) (d : Duration)
    (i id : ObjectId) (z : World S) : Prop where
  lookup : ∀ calls, Get calls w.heap i (key "negated") (.object i) 2 (.normal (.object g),w.heap)
  resolved : Resolved strict w.heap r.root g (.method "Duration" true "negated")
  callable : r.calls g = true
  entered : TemporalInvalid.Enters site w i []
  source : w.internal i = some (.duration d)
  created : Created r w (duration (negateDuration d)) id z

theorem negate (strict : Bool) (h : Home r fn g w) (held : Held r w (duration d) i)
    (valid : (negateDuration d).valid = true) :
    ∃ k v, Negated strict r g w d i k v ∧ Held r v (duration (negateDuration d)) k ∧
      w.extendsHeap v := by
  obtain ⟨k,v,made,stored,ext⟩ := TemporalRound.create r w (p := duration (negateDuration d)) valid
  refine ⟨k,v,⟨?_,resolved strict (.member h.live.first h.live.second h.method),
    h.callable.2,TemporalInvalid.enters held.ready [],held.slot,made⟩,stored,ext⟩
  intro calls
  obtain ⟨_,_,_,_,node⟩ := held.ready
  obtain ⟨_,obj,own⟩ := h.method
  exact ⟨_,Search.parent node rfl rfl (.own obj own),Objects.Read.data⟩

end JsProof.Test262.TemporalRelativeRound
