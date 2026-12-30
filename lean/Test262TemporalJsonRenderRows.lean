import Test262TemporalJsonRenderCall

/-!
Build each inner Array after constructing its receiver. The slot at
index zero holds that exact identity. Loading the outer table in any
later world preserves both the internal slot and expected text.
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

def pair (r : Realm) (i : ObjectId) (s : Text) :=
  Arrays.build (some r.arrayProto) 2 [some (.object i),some (text s)]

def Element (r : Realm) (f : Family) (w : World S) (x : Row) (v : V) (t : World S) :=
  ∃ i u, Constructed r f w x i u ∧
    Arrays.literal (some r.arrayProto) [some (.object i),some (text x.expected)] =
      some (pair r i x.expected) ∧ v = .object u.heap.nodes.length ∧
    t = u.push (pair r i x.expected) none

def Unpack (r : Realm) (f : Family) (w : World S) (x : Row) (v : V) : Prop :=
  ∃ i j, v = .object j ∧ Stored r f w x i ∧
    Reads w.heap j lengthKey (.primitive (.number (.ofNat 2))) ∧
    Reads w.heap j (indexKey 0) (.object i) ∧ Reads w.heap j (indexKey 1) (text x.expected)

theorem element (live : Live r m f w) (ok : Row.check f x = true) :
    ∃ v t, Element r f w x v t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Unpack r f u x v := by
  obtain ⟨i,t,made,item,pres⟩ := construct live ok
  obtain ⟨_,node,_,added⟩ := World.push_state t (pair r i x.expected) none
  have literal : Arrays.literal (some r.arrayProto) [some (.object i),some (text x.expected)] =
      some (pair r i x.expected) := rfl
  refine ⟨_,_,⟨i,t,made,literal,rfl,rfl⟩,World.append pres added,?_⟩
  intro u later
  have found := (later.2 _ _ node).1
  exact ⟨i,_,rfl,item.keep (World.append added later),
    IntrinsicOwn.reads (w := true) (e := false) (c := false) found rfl,
    IntrinsicOwn.reads (w := true) (e := true) (c := true) found
      (Arrays.literal_slot literal 0 (by decide)),
    IntrinsicOwn.reads (w := true) (e := true) (c := true) found
      (Arrays.literal_slot literal 1 (by decide))⟩

inductive Elements (r : Realm) (f : Family) : World S → List Row → Arrays.Slots → World S → Prop where
  | nil {start} : Elements r f start [] [] start
  | cons {start m z x v xs vs} : Element r f start x v m → Elements r f m xs vs z →
      Elements r f start (x::xs) (some v::vs) z

inductive Decodes (r : Realm) (f : Family) (w : World S) : List Row → Arrays.Slots → Prop where
  | nil : Decodes r f w [] []
  | cons {x v xs vs} : Unpack r f w x v → Decodes r f w xs vs → Decodes r f w (x::xs) (some v::vs)

theorem elements (live : Live r m f w) (all : xs.all (Row.check f) = true) :
    ∃ vs t, Elements r f w xs vs t ∧ w.extendsHeap t ∧ vs.length = xs.length ∧
      ∀ u, t.extendsHeap u → Decodes r f u xs vs := by
  induction xs generalizing w with
  | nil => exact ⟨_,_,.nil,World.unchanged _,rfl,fun _ _ => .nil⟩
  | cons x xs ih =>
    rw [List.all_cons] at all
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨v,mid,one,pres,load⟩ := element live ok
    obtain ⟨vs,t,rest,kept,len,read⟩ := ih (live.keep pres) tail
    exact ⟨_,_,.cons one rest,World.append pres kept,congrArg Nat.succ len,
      fun u e => .cons (load u (World.append kept e)) (read u e)⟩

inductive Loaded (r : Realm) (f : Family) (w : World S) (a : ObjectId) : Nat → List Row → Prop where
  | nil {n} : Loaded r f w a n []
  | cons {n x xs v} : Reads w.heap a (indexKey n) v → Unpack r f w x v → Loaded r f w a (n+1) xs →
      Loaded r f w a n (x::xs)

theorem Decodes.load {xs : List Row} {vs : Arrays.Slots} (rows : Decodes r f w xs vs) (n : Nat)
    (lookup : ∀ j v, Arrays.slot vs j = some v → Reads w.heap a (indexKey (n+j)) v) :
    Loaded r f w a n xs := by
  induction rows generalizing n with
  | nil => exact .nil
  | cons one _ ih =>
    refine .cons (lookup 0 _ rfl) one (ih (n+1) ?_)
    intro j v found
    rw [Nat.add_right_comm]
    exact lookup (j+1) v found

theorem Decodes.index {xs : List Row} {vs : Arrays.Slots} (rows : Decodes r f w xs vs)
    {v j} (hit : Arrays.slot vs j = some v) : j < vs.length := by
  induction rows generalizing j with
  | nil => cases hit
  | cons _ _ ih =>
    cases j with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih hit)

end JsProof.Test262.TemporalJsonRender
