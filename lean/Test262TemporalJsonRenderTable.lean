import Test262TemporalJsonRenderRows
import ObjectProxyDispatch

/-!
Create the outer table and perform both calls on each destructured
receiver. The body works for an arbitrary value appended to the
argument list, including an opaque Proxy allocated after the array.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}

def Built (r : Realm) (f : Family) (w : World S) (xs : List Row) (a : ObjectId) (t : World S) : Prop :=
  ∃ vs u o, Elements r f w xs vs u ∧ Arrays.literal (some r.arrayProto) vs = some o ∧
    a = u.heap.nodes.length ∧ t = u.push o none

def Dense (r : Realm) (f : Family) (w : World S) (a : ObjectId) (xs : List Row) : Prop :=
  ∀ u, w.extendsHeap u →
    Reads u.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧ Loaded r f u a 0 xs

theorem build (live : Live r m f w) (ok : xs.all (Row.check f) = true) (small : xs.length ≤ Arrays.maxLength) :
    ∃ a t, Built r f w xs a t ∧ Dense r f t a xs ∧ w.extendsHeap t := by
  obtain ⟨vs,u,elems,pres,len,decoded⟩ := elements live ok
  let o := Arrays.build (some r.arrayProto) vs.length vs
  have bound : vs.length ≤ Arrays.maxLength := by rw [len]; exact small
  have literal : Arrays.literal (some r.arrayProto) vs = some o := by
    rw [Arrays.literal,ite_eq_left bound]
  obtain ⟨_,node,_,kept⟩ := World.push_state u o none
  refine ⟨_,_,⟨_,_,_,elems,literal,rfl,rfl⟩,?_,World.append pres kept⟩
  intro v later
  have found := (later.2 _ _ node).1
  have rows := decoded v (World.append kept later)
  constructor
  · rw [← len]
    exact IntrinsicOwn.reads (w := true) (e := false) (c := false) found rfl
  · apply rows.load
    intro j x hit
    have idx := Nat.lt_of_lt_of_le (rows.index hit) bound
    apply IntrinsicOwn.reads (w := true) (e := true) (c := true) found
    rw [Nat.zero_add,Arrays.literal_slot literal _ idx,hit]
    rfl

inductive Visits (r : Realm) (f : Family) (w : World S) (a : ObjectId) (arg : V) :
    Nat → List Row → Prop where
  | nil {n} : Visits r f w a arg n []
  | cons {n : Nat} {x : Row} {xs : List Row} {i : ObjectId} {v} :
      Reads w.heap a (indexKey n) v → Unpack r f w x v →
      (∃ j, v = .object j ∧ Reads w.heap j (indexKey 0) (.object i)) →
      Printed r .json f w x i →
      invoke .json f w i [] = some (.normal (text x.expected),w.heap) →
      invoke .json f w i [arg] = some (.normal (text x.expected),w.heap) →
      Visits r f w a arg (n+1) xs → Visits r f w a arg n (x::xs)

theorem visit (live : Live r .json f w) (arg : V) {n}
    (rows : Loaded r f w a n xs) : Visits r f w a arg n xs := by
  induction rows with
  | nil => exact .nil
  | cons slot unpack _ ih =>
    obtain ⟨i,j,eq,item,_,read,_⟩ := unpack
    have printed := print_row live item
    refine .cons slot ?_ ⟨j,eq,read⟩ printed (printed.output [] (.inl rfl))
      (printed.output [arg] (.inl rfl)) ih
    exact ⟨i,j,eq,item,by assumption,read,by assumption⟩

/-- The quantified argument admits a Proxy with an abrupt get trap
    and also an arbitrary additional argument supplied by a caller.
    No access to it occurs during the body. -/
def Table (r : Realm) (f : Family) (w : World S) (xs : List Row) (t : World S) : Prop :=
  ∃ a, Built r f w xs a t ∧ w.extendsHeap t ∧
    ∀ u, t.extendsHeap u → ∀ arg : V,
      Reads u.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧ Visits r f u a arg 0 xs

theorem table (live : Live r .json f w) (ok : xs.all (Row.check f) = true)
    (small : xs.length ≤ Arrays.maxLength) : ∃ t, Table r f w xs t := by
  obtain ⟨a,t,made,ready,ext⟩ := build live ok small
  refine ⟨t,a,made,ext,?_⟩
  intro u more arg
  obtain ⟨len,rows⟩ := ready u more
  exact ⟨len,visit (live.keep (World.append ext more)) arg rows⟩

end JsProof.Test262.TemporalJsonRender
