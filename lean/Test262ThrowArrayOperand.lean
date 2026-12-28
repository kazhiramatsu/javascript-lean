import Test262ConcatRealm
import Test262ThrowValueLaws

/-!
Allocation uses the shared Array constructor, including length and brand. The two named arrays start empty and receive three ordered indexed assignments. A new three-argument Array in a throw expression gets a distinct identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open JsProof.Values (Text)
open JsProof.Objects (ObjectId)
open ConcatScripts (Realm initial)
open GeneratorMeta (unpack repack)

structure Triple where
  a : Text
  b : Text
  c : Text
  deriving Lean.ToExpr

def str (msg : Text) := Objects.Value.primitive (.text msg)
def Triple.args (t : Triple) := [str t.a,str t.b,str t.c]

def allocate (h : Realm) (o : Objects.Object) : ObjectId × Realm :=
  let (_,t) := ArrayScripts.allocate (SearchEffects.project h) o
  (h.nodes.length,SearchEffects.merge h t)

def make (args : List Objects.Value) (h : Realm) : Option (ObjectId × Realm) := do
  let o ← Objects.Arrays.construct (some ArrayScripts.arrayProto) args
  pure (allocate h o)

def Made (args : List Objects.Value) (h : Realm) (i : ObjectId) (t : Realm) : Prop :=
  ∃ o, Objects.Arrays.Constructs (some ArrayScripts.arrayProto) args (some o) ∧ allocate h o = (i,t)

theorem make_iff {args h i t} : make args h = some (i,t) ↔ Made args h i t := by
  constructor
  · intro ok
    obtain ⟨o,hit,eq⟩ := unpack ok
    exact ⟨_,Objects.Arrays.construct_iff.mp hit,Option.some.inj eq⟩
  · rintro ⟨_,yes,eq⟩
    exact repack (Objects.Arrays.construct_iff.mpr yes) (congrArg some eq)

theorem Made.fresh {args h i t} (made : Made args h i t) :
    i = h.nodes.length ∧
    (∀ j o, h.node j = some o → t.node j = some o) := by
  obtain ⟨o,_,eq⟩ := made
  cases eq
  exact ⟨rfl,fun _ _ found =>
    Objects.Heap.allocate_preserves (h := SearchEffects.project h) found o⟩

def setup (xs : Triple) (h : Realm) : Option (ObjectId × Realm) := do
  let (i,h) ← make [] h
  let h ← SearchEffects.write h i (Objects.Assign.indexKey 0) (str xs.a)
  let h ← SearchEffects.write h i (Objects.Assign.indexKey 1) (str xs.b)
  let h ← SearchEffects.write h i (Objects.Assign.indexKey 2) (str xs.c)
  pure (i,h)

def Built (xs : Triple) (h : Realm) (i : ObjectId) (t : Realm) :=
  ∃ a b c, Made [] h i a ∧
    SearchEffects.write a i (Objects.Assign.indexKey 0) (str xs.a) = some b ∧
    SearchEffects.write b i (Objects.Assign.indexKey 1) (str xs.b) = some c ∧
    SearchEffects.write c i (Objects.Assign.indexKey 2) (str xs.c) = some t

theorem setup_iff {xs h i t} : setup xs h = some (i,t) ↔ Built xs h i t := by
  constructor
  · intro ok
    obtain ⟨⟨_,a⟩,made,ok⟩ := unpack ok
    obtain ⟨b,x,ok⟩ := unpack ok
    obtain ⟨c,y,ok⟩ := unpack ok
    obtain ⟨_,z,ok⟩ := unpack ok
    cases ok
    exact ⟨a,b,c,make_iff.mp made,x,y,z⟩
  · rintro ⟨_,_,_,made,x,y,z⟩
    exact repack (make_iff.mpr made) (repack x (repack y (repack z rfl)))

structure Names where
  left : ObjectId
  right : ObjectId

inductive Arg where
  | existing (second : Bool)
  | fresh (xs : Triple)
  deriving Lean.ToExpr

def Names.index (n : Names) (second : Bool) := if second then n.right else n.left

def Arg.eval (a : Arg) (n : Names) (h : Realm) : Option (ObjectId × Realm) :=
  match a with
  | .existing second => some (n.index second,h)
  | .fresh xs => make xs.args h

inductive Arg.Ready (n : Names) (h : Realm) : Arg → ObjectId → Realm → Prop where
  | named : Ready n h (.existing second) (n.index second) h
  | created {xs : Triple} : Made xs.args h i t → Ready n h (.fresh xs) i t

theorem arg_iff {a : Arg} {n h i t} : a.eval n h = some (i,t) ↔ Arg.Ready n h a i t := by
  constructor
  · cases a with
    | existing => intro eq;cases eq;exact .named
    | fresh => intro h;exact .created (make_iff.mp h)
  · intro ok
    cases ok with
    | named => rfl
    | created made => exact make_iff.mpr made

end JsProof.Test262.ThrowArray
