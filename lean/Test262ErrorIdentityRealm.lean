import Test262ErrorIdentitySlot

/-!
Fresh intrinsic environments have disjoint constructor and prototype identities. The private class pairs are reserved in advance. Only a lexical class declaration gives the script a reference to a derived pair. Both layers of the default super chain are checked against the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

inductive Kind where
  | basic (family : Family)
  | aggregate | suppressed
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.name : Kind → String
  | .basic f => f.name
  | .aggregate => "AggregateError"
  | .suppressed => "SuppressedError"

def Kind.read : String → Option Kind
  | "AggregateError" => some .aggregate
  | "SuppressedError" => some .suppressed
  | x => (Family.read x).map Kind.basic

def standard : List Kind := [.basic .error,.basic .eval,.basic .range,.basic .reference,
  .basic .syntaxError,.basic .typeError,.basic .uri]

def kinds := standard ++ [.aggregate,.suppressed]

inductive Target where
  | here | other | child
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.offset : Target → Nat
  | .here => 6
  | .other => 24
  | .child => 42

def Kind.index : Kind → Nat
  | .basic f => f.ctor - 3
  | .aggregate => 14
  | .suppressed => 16

def Target.ctor (r : Target) (k : Kind) := r.offset + k.index
def Target.proto (r : Target) (k : Kind) := r.ctor k + 1

def Target.functionRoot : Target → ObjectId
  | .other => 3
  | _ => 1
def Target.objectRoot : Target → ObjectId
  | .other => 2
  | _ => 0

def Target.parent (r : Target) (k : Kind) :=
  if r = .child then Target.here.ctor k
  else if k = .basic .error then r.functionRoot else r.ctor (.basic .error)
def Target.parentProto (r : Target) (k : Kind) :=
  if r = .child then Target.here.proto k
  else if k = .basic .error then r.objectRoot else r.proto (.basic .error)

def prototypeKey := varKey "prototype"
def constructorKey := varKey "constructor"

def Target.functionObject (r : Target) (k : Kind) : Object :=
  { prototype := some (r.parent k)
    properties := [(prototypeKey,.data (.object (r.proto k)) false false false)] }

def Target.prototypeObject (r : Target) (k : Kind) : Object :=
  { prototype := some (r.parentProto k)
    properties := [(constructorKey,.data (.object (r.ctor k)) true false true)] }

def Target.nodes (r : Target) :=
  kinds.flatMap fun k => [r.functionObject k,r.prototypeObject k]

def seed : Store := ⟨[({} : Object), {prototype := some 0}, ({} : Object), {prototype := some 2}, {prototype := some 0}, {prototype := some 2}] ++
   Target.here.nodes ++ Target.other.nodes ++ Target.child.nodes ++ [{prototype := some 0},{prototype := some 2}],[]⟩

theorem linked (r : Target) (k : Kind) :
    seed.node (r.ctor k) = some (r.functionObject k) ∧
    seed.node (r.proto k) = some (r.prototypeObject k) ∧
    r.ctor k < seed.nodes.length ∧ r.proto k < seed.nodes.length := by
  cases r <;> cases k with
  | basic f => cases f <;> exact ⟨rfl,rfl,by decide,by decide⟩
  | aggregate | suppressed => exact ⟨rfl,rfl,by decide,by decide⟩

theorem disjoint (a b : Kind) :
    Target.here.proto a ≠ Target.other.proto b ∧
    Target.here.ctor a ≠ Target.other.ctor b ∧
    Target.other.proto a ≠ Target.child.proto b := by
  have lim : ∀ k : Kind, k.index ≤ 16 := by
    intro k
    cases k with
    | basic f => cases f <;> decide
    | aggregate | suppressed => decide
  have first : 6 + a.index < 24 + b.index :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left (lim a) _) (by decide))
      (Nat.le_add_right _ _)
  have second : 24 + a.index < 42 + b.index :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left (lim a) _) (by decide))
      (Nat.le_add_right _ _)
  exact ⟨Nat.ne_of_lt (Nat.succ_lt_succ first),Nat.ne_of_lt first,Nat.ne_of_lt (Nat.succ_lt_succ second)⟩

structure Ready (h : Store) : Prop where
  live : Live h
  absent : ∀ i, i < seed.nodes.length → isError h (.object i) = false
  keeps : ∀ i o, seed.node i = some o → h.node i = some o
  length : seed.nodes.length ≤ h.nodes.length

theorem ready : Ready seed := ⟨fun _ m => (by cases m),fun _ _ => rfl,fun _ _ p => p,Nat.le_refl _⟩

theorem Ready.placed {h : Store} (ok : Ready h) (flag : Bool) (o : Object) :
    Ready (place h flag o).2 := by
  refine ⟨ok.live.next flag o,fun i lt =>
    (old_brand _ _ _ (Nat.lt_of_lt_of_le lt ok.length)).trans (ok.absent i lt),
    fun i a original => place_preserves _ _ (ok.keeps i a original),?_⟩
  have le : seed.nodes.length ≤ (h.nodes ++ [o]).length := by
    rw [List.length_append]
    exact Nat.le_trans ok.length (Nat.le_add_right _ _)
  cases flag <;> exact le

theorem Ready.proto {h : Store} (ok : Ready h) (r : Target) (k : Kind)
    (call : Calls (List ObjectId)) :
    Get call h (r.ctor k) prototypeKey (.object (r.ctor k)) 1 (.normal (.object (r.proto k)),h) :=
  ⟨_,.own (ok.keeps _ _ (linked r k).1) rfl,.data⟩

theorem Ready.super {h : Store} (ok : Ready h) (k : Kind) :
    Lineage.direct h (Target.child.ctor k) = some (.normal (.object (Target.here.ctor k)),h) ∧
    Lineage.direct h (Target.child.proto k) = some (.normal (.object (Target.here.proto k)),h) := by
  have p := ok.keeps _ _ (linked .child k).1
  have q := ok.keeps _ _ (linked .child k).2.1
  exact ⟨by rw [Lineage.direct,p];rfl,by rw [Lineage.direct,q];rfl⟩

end JsProof.Test262.ErrorIdentity
