import Test262TemporalPrimitiveOptionsWalk

/-!
Follow the original declaration order and require every sample to
reject. A callback traversal additionally needs present array indices
for the captured length. The literal retains every own slot across
the entire run.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}
variable {g : Group}

def Present (w : World S) (a : ObjectId) (l : List V) :=
  ∀ t, w.extendsHeap t → ∀ k x, Arrays.slot (l.map some) k = some x →
    IntrinsicOwn.Present t.heap a (indexKey k) true

theorem dense (h : Tests r w p a l t) : Present t a l := by
  obtain ⟨m,_,obj,lit,rfl,rfl⟩ := h
  obtain ⟨_,node,_⟩ := World.push_state m obj none
  have length : l.length ≤ Arrays.maxLength := by
    have fresh := lit
    rw [Arrays.literal,List.length_map] at fresh
    split at fresh
    · assumption
    · cases fresh
  intro u ext k x hit
  refine ⟨_,(ext.2 _ _ node).1,?_⟩
  rw [Arrays.literal_slot lit k (Nat.lt_of_lt_of_le (TemporalTypes.index hit) length),hit]
  rfl

def Start (strict : Bool) (r : Realm) (p : Program) (w : World S)
    (i : ObjectId) (g : Group) (a : ObjectId) (l : List V) (t : World S) :=
  ∃ m, if p.valuesFirst then Tests r w p a l m ∧ Setup strict r p.site m p.plan i g t
       else Setup strict r p.site w p.plan i g m ∧ Tests r m p a l t

structure Prepared (strict : Bool) (r : Realm) (p : Program) (w : World S)
    (i : ObjectId) (g : Group) (a : ObjectId) (l : List V) (t : World S) : Prop where
  run : Start strict r p w i g a l t
  initial : Initialized r p.site t i g
  items : Available t a l.length 0 l
  noHoles : p.callback = true → Present t a l
  every : l.all (wrong (parameter p.site)) = true
  ext : w.extendsHeap t

theorem prepare (strict : Bool) (r : Realm) (w : World S) (ok : check p = true) :
    ∃ i g a l t, Prepared strict r p w i g a l t := by
  have valid : p.plan.valid p.site = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  cases first : p.valuesFirst with
  | false =>
    obtain ⟨i,g,m,init,ready,grow⟩ := setup strict r w valid
    obtain ⟨a,l,t,arr,seen,ext,bad⟩ := tests r m ok
    refine ⟨i,g,a,l,t,⟨m,?_⟩,ready.keep ext,seen,fun _ => dense arr,bad,World.append grow ext⟩
    rw [first]
    exact ⟨init,arr⟩
  | true =>
    obtain ⟨a,l,m,arr,seen,ext,bad⟩ := tests r w ok
    obtain ⟨i,g,t,init,ready,grow⟩ := setup strict r m valid
    refine ⟨i,g,a,l,t,⟨m,?_⟩,ready,seen.later grow,?_,bad,World.append ext grow⟩
    · rw [first]
      exact ⟨arr,init⟩
    · intro _ u later
      exact dense arr u (World.append grow later)

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ i g a l m, Prepared strict r p w i g a l m ∧ Context r e p.site m i ∧
    Rounds strict r e p.site i a l m g t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ ∀ {S : Type} {r e} {w : World S},
    Global r e p.site w → Clean r w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have listed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  refine ⟨TemporalBuiltin.listed listed,?_⟩
  intro S r e w global clean
  obtain ⟨i,g,a,l,m,start⟩ := prepare strict r w ok
  have ctx : Context r e p.site m i :=
    ⟨global.preserved start.ext,clean.preserved start.ext,start.initial.1⟩
  obtain ⟨t,loop,ext⟩ := rounds strict ctx start.initial.2 start.items start.every
  exact ⟨t,i,g,a,l,m,start,ctx,loop,World.append start.ext ext⟩

open TemporalInvalid.Example in
theorem realized {strict : Bool} (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Clean r w ∧ Executed strict r e p w t := by
  obtain ⟨_,node,_,pres⟩ := World.push_state (world p.site) (box "constructor" 9) none
  let start := (world p.site).push (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ p.site (start.push {} none) :=
    ⟨(live p.site).preserved (World.append pres later),
      ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clean realm (world p.site) := ⟨{},rfl,rfl,fun _ => rfl⟩
  have ready := clean.preserved (World.append pres later)
  obtain ⟨t,run⟩ := h.2 g ready
  exact ⟨_,_,_,t,g,ready,run⟩

end JsProof.Test262.TemporalPrimitiveOptions
