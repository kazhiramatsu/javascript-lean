import Test262TemporalInvalidRun

/-!
Materialize nested literal pairs, then a dense outer array. A row
remains readable across the fresh constructors, optional argument
records and caught exceptions of earlier iterations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal Values
open GeneratorMeta (V)
open IntrinsicOwn (Reads HasSlot)
open Assign (indexKey lengthKey)

variable {S : Type} {r : Realm} {w t u : World S} {a : ObjectId}

def text (x : Text) : V := .primitive (.text x)

def pair (r : Realm) (x y : Text) : Object :=
  Arrays.build (some r.arrayProto) 2 [some (text x),some (text y)]

inductive Element (r : Realm) (w : World S) : Row → V → World S → Prop where
  | plain {x} : Element r w ⟨x,none⟩ (text x) w
  | tuple {x y} :
      Arrays.literal (some r.arrayProto) [some (text x),some (text y)] = some (pair r x y) →
      Element r w ⟨x,some y⟩ (.object w.heap.nodes.length) (w.push (pair r x y) none)

inductive Unpack (w : World S) : Row → V → Prop where
  | plain {x} : Unpack w ⟨x,none⟩ (text x)
  | tuple {x y i} :
      Reads w.heap i lengthKey (.primitive (.number (.ofNat 2))) →
      Reads w.heap i (indexKey 0) (text x) → Reads w.heap i (indexKey 1) (text y) →
      Unpack w ⟨x,some y⟩ (.object i)

theorem element (r : Realm) (w : World S) (row : Row) :
    ∃ v t, Element r w row v t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Unpack u row v := by
  obtain ⟨x,_|y⟩ := row
  · exact ⟨_,_,.plain,World.unchanged _,fun _ _ => .plain⟩
  · obtain ⟨_,node,_,pres⟩ := World.push_state w (pair r x y) none
    refine ⟨_,_,.tuple rfl,pres,?_⟩
    intro u later
    have found := (later.2 _ _ node).1
    have literal : Arrays.literal (some r.arrayProto) [some (text x),some (text y)] =
        some (pair r x y) := rfl
    exact .tuple (IntrinsicOwn.reads (w := true) (e := false) (c := false) found rfl)
      (IntrinsicOwn.reads (w := true) (e := true) (c := true) found
        (Arrays.literal_slot literal 0 (by decide)))
      (IntrinsicOwn.reads (w := true) (e := true) (c := true) found
        (Arrays.literal_slot literal 1 (by decide)))

inductive Elements (r : Realm) : World S → List Row → Arrays.Slots → World S → Prop where
  | nil {start} : Elements r start [] [] start
  | cons {start m z x v xs vs} : Element r start x v m → Elements r m xs vs z →
      Elements r start (x::xs) (some v::vs) z

inductive Decodes (w : World S) : List Row → Arrays.Slots → Prop where
  | nil : Decodes w [] []
  | cons {x v xs vs} : Unpack w x v → Decodes w xs vs → Decodes w (x::xs) (some v::vs)

theorem elements (r : Realm) (w : World S) (xs : List Row) :
    ∃ vs t, Elements r w xs vs t ∧ w.extendsHeap t ∧ vs.length = xs.length ∧
      ∀ u, t.extendsHeap u → Decodes u xs vs := by
  induction xs generalizing w with
  | nil => exact ⟨_,_,.nil,World.unchanged _,rfl,fun _ _ => .nil⟩
  | cons x xs ih =>
    obtain ⟨v,m,one,pres,load⟩ := element r w x
    obtain ⟨vs,t,rest,kept,len,read⟩ := ih m
    exact ⟨_,_,.cons one rest,World.append pres kept,congrArg Nat.succ len,
      fun u e => .cons (load u (World.append kept e)) (read u e)⟩

inductive Loaded (w : World S) (a : ObjectId) : Nat → List Row → Prop where
  | nil {n} : Loaded w a n []
  | cons {n x xs v} : Reads w.heap a (indexKey n) v → Unpack w x v → Loaded w a (n+1) xs →
      Loaded w a n (x::xs)

theorem Decodes.load {xs : List Row} {vs : Arrays.Slots} (rows : Decodes w xs vs) (n : Nat)
    (lookup : ∀ j v, Arrays.slot vs j = some v → Reads w.heap a (indexKey (n+j)) v) :
    Loaded w a n xs := by
  induction rows generalizing n with
  | nil => exact .nil
  | cons one _ ih =>
    refine .cons (lookup 0 _ rfl) one (ih (n+1) ?_)
    intro j v found
    rw [Nat.add_right_comm]
    exact lookup (j+1) v found

theorem Decodes.index {xs : List Row} {vs : Arrays.Slots} (rows : Decodes w xs vs)
    {v j} (hit : Arrays.slot vs j = some v) : j < vs.length := by
  induction rows generalizing j with
  | nil => cases hit
  | cons _ _ ih =>
    cases j with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih hit)

end JsProof.Test262.TemporalInvalid
