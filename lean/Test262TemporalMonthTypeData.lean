import Test262TemporalISOResolution
import ObjectStringConversion

/-!
Primitive month code samples and a fresh ordinary object with an own arrow returning a number. Its inferred name is toString. Reserve symbol 1 for @@toPrimitive. The concrete realm starts user symbols at 2.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii str)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan prepared)
open TemporalISOResolution (Context site keys supported leading)
open Conversion (toStringKey)
open Values (Datum)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {x y : V}

inductive Sample where
  | number (n : Nat)
  | big (n : Nat)
  | flag (b : Bool)
  | null
  | symbol
  | box (n : Nat)
  deriving Lean.ToExpr

def Sample.ok : Sample → Bool
  | .number n | .big n | .box n => decide (n < 10)
  | _ => true

def numeral (n : Nat) : V := .primitive (.number (.ofNat n))

def textOf (x : Number) : Option Text := do
  let n ← (List.range 10).find? fun i => decide (x = .ofNat i)
  return [48+n]

def codec : Strings.Codec :=
  ⟨textOf,fun z => if 0 ≤ z ∧ z < 10 then some [48+z.toNat] else none,fun _ => none⟩

/-- Numbers and BigInts in this fragment are single decimal digits. -/
theorem digit {n : Nat} (small : n < 10) :
    codec.asText (numeral n) = some (.normal [48+n]) ∧
    codec.asText (.primitive (.big n)) = some (.normal [48+n]) := by
  have split {a b : Nat} (h : a < b+1) : a = b ∨ a < b :=
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).symm
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  rcases split small with rfl | small
  · exact ⟨rfl,rfl⟩
  exact False.elim (Nat.not_lt_zero _ small)

structure Environment (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family)
    (w : World S) : Prop where
  ctx : Context r e fn f w
  missing : ∃ o, w.heap.node r.objectProto = some o ∧ o.prototype = none ∧
    o.own (.symbol 1) = none

theorem Environment.more (env : Environment r e fn f w) (ext : w.extendsHeap t) :
    Environment r e fn f t := by
  obtain ⟨o,node,absent⟩ := env.missing
  exact ⟨env.ctx.more ext,_,(ext.2 _ _ node).1,absent⟩

def initial (f : Family) := {TemporalISOResolution.initial f with symbol := 2}

theorem witness (f : Family) :
    Environment TemporalDurationReject.Example.realm ⟨8,9⟩ 11 f (initial f) :=
  ⟨(TemporalISOResolution.witness f).more ⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩,{},rfl,rfl,rfl⟩

def arrowFunction (fn : ObjectId) : Object :=
  (TemporalDurationReject.closure fn).put (key "name") (.data (str "toString") false false true)

def box (r : Realm) (id : ObjectId) : Object :=
  ({prototype := some r.objectProto} : Object).put toStringKey (.fresh (.object id))

def makeBox (r : Realm) (fn : ObjectId) (w : World S) :=
  (w.push (box r (w.heap.nodes.length+1)) none).push (arrowFunction fn) none

structure Boxed (r : Realm) (fn i j : ObjectId) (w : World S) : Prop where
  active : w.heap.node i = some (box r j)
  unbranded : w.internal i = none
  arrow : w.heap.node j = some (arrowFunction fn)
  distinct : i ≠ j

theorem Boxed.more (h : Boxed r fn i j w) (ext : w.extendsHeap t) : Boxed r fn i j t :=
  ⟨(ext.2 _ _ h.active).1,(ext.2 _ _ h.active).2.trans h.unbranded,
    (ext.2 _ _ h.arrow).1,h.distinct⟩

theorem allocated (r : Realm) (fn : ObjectId) (w : World S) :
    Boxed r fn w.heap.nodes.length (w.heap.nodes.length+1) (makeBox r fn w) ∧
    w.extendsHeap (makeBox r fn w) := by
  let u := w.push (box r (w.heap.nodes.length+1)) none
  have len : u.heap.nodes.length = w.heap.nodes.length+1 := by
    change (w.heap.nodes ++ [_]).length = _
    rw [List.length_append]; rfl
  obtain ⟨_,node,slot,wu⟩ := World.push_state w (box r (w.heap.nodes.length+1)) none
  obtain ⟨_,next,_,ut⟩ := World.push_state u (arrowFunction fn) none
  rw [len] at next
  exact ⟨⟨(ut.2 _ _ node).1,(ut.2 _ _ node).2.trans slot,next,Nat.ne_of_lt (Nat.lt_succ_self _)⟩,
    World.append wu ut⟩

end JsProof.Test262.TemporalMonthType
