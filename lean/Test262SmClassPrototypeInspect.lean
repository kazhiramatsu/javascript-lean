import Test262SmClassPrototypeRead
import Test262SmClassPrototypeDeep

/-!
Materialize the complete own descriptor, read all four fields and check the prototype object. The outer test also asks Object.getPrototypeOf and Object.isExtensible on the actual object read through .value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


def verify (h : Store) (i : Nat) (k : String) (v : V) : Option Unit := do
  let x ← Indexed.read h i (key k)
  guard (HarnessSelf.equal x v)

theorem verify_iff {h i k v} :
    verify h i k v = some () ↔ Indexed.read h i (key k) = some v := by
  constructor
  · intro ok
    obtain ⟨_,got,cmp⟩ := unpack ok
    cases (HarnessSelf.same_iff _ _).mp (guarded cmp)
    exact got
  · intro got
    exact repack got (held ((HarnessSelf.same_iff _ _).mpr rfl))

def snapshot (h : Store) (i : Nat) (g : Goal) : Option (Nat × Store) := do
  let o ← h.node i
  let d ← o.own (key "prototype")
  let (j,t) := h.allocate (IntrinsicOwn.materialize 0 d)
  let () ← verify t j "writable" (flag g.writable)
  let () ← verify t j "configurable" (flag g.configurable)
  let () ← verify t j "enumerable" (flag g.enumerable)
  let .object p ← Indexed.read t j (key "value") | none
  let b ← t.node p
  guard (decide (b.prototype = some 0))
  guard (HarnessSelf.equal (flag b.extensible) (flag g.extensible))
  pure (p,t)

def Inspected (h : Store) (i : Nat) (g : Goal) (p : Nat) (t : Store) :=
  ∃ o d b j, h.node i = some o ∧ o.own (key "prototype") = some d ∧
    IntrinsicOwn.getOwnDescriptor h i 0 (key "prototype") = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t 0 j d ∧
    Indexed.read t j (key "writable") = some (flag g.writable) ∧
    Indexed.read t j (key "configurable") = some (flag g.configurable) ∧
    Indexed.read t j (key "enumerable") = some (flag g.enumerable) ∧
    Indexed.read t j (key "value") = some (.object p) ∧
    t.node p = some b ∧ b.prototype = some 0 ∧ b.extensible = g.extensible

theorem snapshot_iff {h i g p t} : snapshot h i g = some (p,t) ↔ Inspected h i g p t := by
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨d,own,ok⟩ := unpack ok
    obtain ⟨⟨⟩,w,ok⟩ := unpack ok
    obtain ⟨⟨⟩,c,ok⟩ := unpack ok
    obtain ⟨⟨⟩,e,ok⟩ := unpack ok
    obtain ⟨v,read,ok⟩ := unpack ok
    cases v with
    | object j =>
      obtain ⟨b,got,ok⟩ := unpack ok
      obtain ⟨_,parent,ok⟩ := unpack ok
      obtain ⟨_,ext,done⟩ := unpack ok
      cases done
      refine ⟨_,_,_,_,node,own,?_,IntrinsicOwn.created h 0 d,verify_iff.mp w,
        verify_iff.mp c,verify_iff.mp e,read,got,of_decide_eq_true (guarded parent),?_⟩
      · rw [IntrinsicOwn.getOwnDescriptor,node]
        change some (IntrinsicOwn.fromDescriptor h 0 (o.own _)) = _
        rw [own];rfl
      · have eq := (HarnessSelf.same_iff _ _).mp (guarded ext)
        exact Values.Datum.flag.inj (Value.primitive.inj eq)
    | _ => cases ok
  · rintro ⟨o,d,b,j,node,own,made,_,w,c,e,read,got,parent,ext⟩
    rw [IntrinsicOwn.getOwnDescriptor,node] at made
    change some (IntrinsicOwn.fromDescriptor h 0 (o.own _)) = _ at made
    rw [own] at made
    change some (.normal (.object h.nodes.length),(h.allocate (IntrinsicOwn.materialize 0 d)).2) =
      some ((.normal (.object j) : Objects.Completion V),t) at made
    cases made
    refine repack node (repack own (repack (verify_iff.mpr w) (repack (verify_iff.mpr c)
      (repack (verify_iff.mpr e) (repack read (repack got ?_))))))
    exact repack (held (decide_eq_true parent)) (repack
      (held ((HarnessSelf.same_iff _ _).mpr (congrArg flag ext))) rfl)

end JsProof.Test262.SmClassPrototype
