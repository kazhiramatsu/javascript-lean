import Test262ClassAsiEffect
import Test262ClassProcess

/-!
All observations use the post-construction heap. Own tests and
ordinary Gets are separate operations. This keeps a missing field
distinct from an own field with value undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAsi
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled capture fill stage)
open ClassStatic (blank)
open CompoundAccess (constant)

def runner : ClassProcess.Runner Expression := ⟨plain,eval,init⟩

def Start.setup : Start → Option World
  | .empty => some SuperErrors.initial
  | .object =>
    let (v,t) := ObjectBox.literalObject SuperErrors.initial []
    some (put t "obj" v)
  | .array x y z => do
    let h := put (put SuperErrors.initial "x" (num x)) "y" (num y)
    let (v,t) ← ObjectBox.literalArray h [num z]
    return put t "z" v

def Target.resolve (h : World) : Target → Option ObjectId
  | .ctor => ClassDefault.objectId h "C"
  | .proto => ClassDefault.prototype h "C"
  | .local => ClassDefault.objectId h "c"
  | .object => ClassDefault.objectId h "obj"

def observe (h : World) : Query → Option World
  | .own target k b => do
    let id ← target.resolve h
    let o ← h.node id
    guard (decide ((o.own (.string k)).isSome = b))
    return h
  | .same target k v => do
    let id ← target.resolve h
    let (.normal actual,t) ← get plain.calls h id (.string k) (.object id) h.nodes.length | none
    guard (decide (actual = v))
    return t

def Observed (h : World) : Query → World → Prop
  | .own target k b,t =>
    ∃ id o, target.resolve h = some id ∧ h.node id = some o ∧
      (o.own (.string k)).isSome = b ∧ h = t
  | .same target k v,t =>
    ∃ id, target.resolve h = some id ∧
      Get plain.calls h id (.string k) (.object id) h.nodes.length (.normal v,t)

def replay (h : World) : List Query → Option World
  | [] => some h
  | q::qs => do replay (← observe h q) qs

inductive Observations : World → List Query → World → Prop where
  | nil : Observations h [] h
  | cons : Observed h q t → Observations t qs z → Observations h (q::qs) z

variable {h t : World} {q : Query} {qs : List Query}

theorem observe_iff : observe h q = some t ↔ Observed h q t := by
  cases q with
  | own dest k b =>
    constructor
    · intro ok
      obtain ⟨_,id,ok⟩ := unpack ok
      obtain ⟨_,node,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      exact ⟨_,_,id,node,of_decide_eq_true (guarded same),rfl⟩
    · rintro ⟨_,_,id,node,same,rfl⟩
      exact repack id (repack node (repack (by rw [decide_eq_true same];rfl) rfl))
  | same dest k v =>
    constructor
    · intro ok
      obtain ⟨_,id,ok⟩ := unpack ok
      obtain ⟨⟨tag,_⟩,seen,ok⟩ := unpack ok
      cases tag <;> try cases ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at seen
      exact ⟨_,id,get_iff.mpr seen⟩
    · rintro ⟨_,id,seen⟩
      refine repack id (repack (get_iff.mp seen) ?_)
      exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl

theorem replay_iff : replay h qs = some t ↔ Observations h qs t := by
  constructor
  · induction qs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons q qs ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .cons (observe_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons step _ ih => exact repack (observe_iff.mpr step) ih
end JsProof.Test262.ClassAsi
