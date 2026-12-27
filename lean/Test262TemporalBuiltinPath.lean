import Test262TemporalBuiltinSyntax

/-!
Start with the intrinsic Temporal namespace. Every component of a tested
path is an actual ordinary Get. The destructured name, when present, is
a fresh lexical constant. In particular it is not a new global property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalBuiltin
open Objects
open GeneratorMeta (V str key ascii)
open IntrinsicOwn (HasSlot Reads)

variable {S : Type} {h : Heap S} {i root : ObjectId}

def ValueSlot (h : Heap S) (i : ObjectId) (x : String) (v : ObjectId) :=
  HasSlot h i (key x) (.data (.object v) true false true)

def PrototypeSlot (h : Heap S) (i v : ObjectId) :=
  HasSlot h i (key "prototype") (.data (.object v) false false false)

inductive Paths (h : Heap S) (root i : ObjectId) : Target → Prop where
  | now : ValueSlot h root "Now" i → Paths h root i .now
  | ctor : ValueSlot h root x i → Paths h root i (.ctor x)
  | method : ValueSlot h root x j → ValueSlot h j k i → Paths h root i (.method x false k)
  | member : ValueSlot h root x j → PrototypeSlot h j u → ValueSlot h u k i →
      Paths h root i (.method x true k)
  | instanceProto : ValueSlot h root x j → PrototypeSlot h j i →
      Paths h root i (.instanceProto x)

def Bound (strict : Bool) (x : String) (j : ObjectId) : Prop :=
  ∀ global, ∃ (before after : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) (key x) .constant = some before ∧
    before.read (.script strict) (key x) = none ∧
    before.initialize (key x) (.object j) = some after ∧
    after.read (.script strict) (key x) = some (.object j) ∧
    after.target = global ∧ ∀ v, after.assign (.script strict) (key x) v = none

theorem bound (strict : Bool) (x : String) (j : ObjectId) : Bound strict x j := by
  intro global
  let a := TopLevel.Env.mk global []
  let b := a.push (key x) TopLevel.Kind.constant.initial
  let c := b.push (key x) ⟨some (.object j),false⟩
  refine ⟨b,c,rfl,?_,?_,?_,rfl,?_⟩
  · rw [TopLevel.read_head]; rfl
  · exact TopLevel.initialize_head _ _ _ _
  · rw [TopLevel.read_head]
  · exact TopLevel.immutable _ _ _ _

inductive Resolved (strict : Bool) (h : Heap S) (root i : ObjectId) : Target → Prop where
  | now : Reads h root (key "Now") (.object i) → Resolved strict h root i .now
  | ctor : Reads h root (key x) (.object i) → Resolved strict h root i (.ctor x)
  | method : Reads h root (key x) (.object j) → Reads h j (key k) (.object i) →
      Resolved strict h root i (.method x false k)
  | member : Reads h root (key x) (.object j) → Reads h j (key "prototype") (.object u) →
      Reads h u (key k) (.object i) → Resolved strict h root i (.method x true k)
  | instanceProto : Reads h root (key x) (.object j) → Bound strict x j →
      Reads h j (key "prototype") (.object i) → Resolved strict h root i (.instanceProto x)

theorem resolved {s : Target} (strict : Bool) (path : Paths h root i s) :
    Resolved strict h root i s := by
  cases path with
  | now a => exact .now (HasSlot.read a)
  | ctor a => exact .ctor (HasSlot.read a)
  | method a b => exact .method (HasSlot.read a) (HasSlot.read b)
  | member a b c => exact .member (HasSlot.read a) (HasSlot.read b) (HasSlot.read c)
  | instanceProto a b => exact .instanceProto (HasSlot.read a) (bound _ _ _) (HasSlot.read b)

end JsProof.Test262.TemporalBuiltin
