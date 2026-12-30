import Test262TemporalZonePrototypeInvoke

/-!
Run all calls in source order using the same argument. Only after the
last return is a fresh expected array allocated. The original log and
this array have different identities and their own lengths are both zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)
open TemporalInvalid (MemberLookup Enters New)
open TemporalFast (enabled content)

inductive Sequence (strict : Bool) (op : TemporalInvalid.Op) (i : ObjectId) (n : Int) (a : Civil) :
    List Task → World Unit → World Unit → Prop where
  | done : Sequence strict op i n a [] w w
  | next : Invoked strict op i n a q w t → Sequence strict op i n a qs t u →
      Sequence strict op i n a (q :: qs) w u

variable {s : Site} {op : TemporalInvalid.Op} {w u t z : World Unit} {q : Task}
  {i j : ObjectId} {strict : Bool} {peer : Option Payload} {x : Input}
  {a : Civil} {n : Int} {out : ISO.Result}
variable {base startW : World Unit} {p : Program} {qs : List Task}

theorem run (good : Verified p n a)
    (started : Started strict (target p.op) p.zoned n base i startW) (ext : startW.extendsHeap w)
    (all : qs.all (attempt p.op n a) = true) :
    ∃ u, Sequence strict p.op i n a qs w u ∧ startW.extendsHeap u := by
  induction qs generalizing w with
  | nil => exact ⟨_,.done,ext⟩
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨t,call,wt⟩ := invoke started ext good.zone good.day head
    obtain ⟨u,next,su⟩ := ih (World.append ext wt) tail
    exact ⟨u,.next call next,su⟩

open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)

def length (w : World Unit) (i n : Nat) :=
  Reads w.heap i lengthKey (.primitive (.number (.ofNat n)))

theorem lengths (h : w.heap.node i = some empty) : length w i 0 :=
  IntrinsicOwn.reads (w := true) (e := false) (c := false) h rfl

structure Visited (w : World Unit) : Prop where
  size : length w 21 names.length
  elements : ∀ j y, Arrays.slot fields j = some y → j < Arrays.maxLength → Reads w.heap 21 (indexKey j) y

theorem visits (h : w.heap.node 21 = some list) : Visited w := by
  refine ⟨IntrinsicOwn.reads (w := true) (e := false) (c := false) h rfl,?_⟩
  intro j y seen lt
  apply IntrinsicOwn.reads (w := true) (e := true) (c := true) h
  rw [Arrays.literal_slot pristine.2.2.2.1 j lt,seen]
  rfl

structure Unchanged (w : World Unit) (j : ObjectId) (t : World Unit) : Prop where
  literal : Arrays.literal (some 2) [] = some empty
  fresh : w.heap.node j = none
  created : j = w.heap.nodes.length ∧ t = w.push empty none
  arrays : t.heap.node 20 = some empty ∧ t.heap.node j = some empty ∧ j ≠ 20
  compare : length t 20 0 ∧ length t j 0

theorem compare (h : w.heap.node 20 = some empty) :
    ∃ j t, Unchanged w j t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w empty none
  have first := (ext.2 _ _ h).1
  exact ⟨_,_,⟨pristine.2.2.2.2,fresh,⟨rfl,rfl⟩,⟨first,node,Nat.ne_of_gt (Heap.node_lt h)⟩,
    lengths first,lengths node⟩,ext⟩

def Executed (strict : Bool) (p : Program) (n : Int) (a : Civil) (t : World Unit) :=
  ∃ w i u v j, Visited (world (target p.op)) ∧ Started strict (target p.op) p.zoned n w i u ∧
    TemporalBuiltin.Bound strict "actual" 20 ∧ TemporalBuiltin.Bound strict "arg" i ∧
    Sequence strict p.op i n a p.tasks u v ∧ Unchanged v j t ∧ Branded (target p.op) t i n

theorem realized (strict : Bool) (h : Verified p n a) : ∃ t, Executed strict p n a t := by
  obtain ⟨w,booted⟩ := boot strict (family p.op)
  obtain ⟨i,u,built,wu⟩ := start booted h.argument
  obtain ⟨v,calls,uv⟩ := run h built (World.unchanged u) h.calls
  obtain ⟨j,t,same,vt⟩ := compare (((World.append wu uv).2 _ _ booted.home.actual).1)
  exact ⟨t,w,i,u,v,j,visits rfl,built,TemporalBuiltin.bound _ _ _,
    TemporalBuiltin.bound _ _ _,calls,same,built.later (World.append uv vt)⟩

end JsProof.Test262.TemporalZonePrototype
