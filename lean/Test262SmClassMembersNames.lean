import Test262SmClassMembersQuery

/-!
Every name assertion reads the selected object, including numeric names and accessor prefixes. The second client builds arrays of the selected methods in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

theorem held {P : Prop} [Decidable P] (p : P) : (guard P : Option Unit) = some () := by
  unfold guard
  rw [ite_eq_left p]
  rfl

def inspect (h : Store) : List Test → Option Store
  | [] => some h
  | (q,s)::qs => do
    let (f,t) ← select h none q
    let v ← Indexed.read t f (key "name")
    guard (HarnessSelf.equal v (.primitive (.text s)))
    inspect t qs

inductive Inspected : Store → List Test → Store → Prop
  | nil : Inspected h [] h
  | next : Selected h none q f t →
      Indexed.read t f (key "name") = some (.primitive (.text s)) →
      Inspected t qs z → Inspected h ((q,s)::qs) z

theorem inspect_iff {h qs z} : inspect h qs = some z ↔ Inspected h qs z := by
  constructor
  · induction qs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons a qs ih =>
      rcases a with ⟨q,s⟩
      intro ok
      obtain ⟨⟨f,t⟩,sel,ok⟩ := unpack ok
      obtain ⟨v,read,ok⟩ := unpack ok
      obtain ⟨_,check,rest⟩ := unpack ok
      cases (HarnessSelf.same_iff _ _).mp (guarded check)
      exact .next (select_iff.mp sel) read (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next sel read _ ih =>
      exact repack (select_iff.mpr sel) (repack read
        (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) ih))

theorem Inspected.first {h q s qs z} (ok : Inspected h ((q,s)::qs) z) :
    ∃ f t, Selected h none q f t ∧
      (∀ call, Get call t f (key "name") (.object f) t.nodes.length
        (.normal (.primitive (.text s)),t)) ∧ Inspected t qs z := by
  cases ok with
  | next sel read rest => exact ⟨_,_,sel,Indexed.get_data read,rest⟩

def gather (h : Store) (x : Nat) : List Probe → Option (List Nat × Store)
  | [] => some ([],h)
  | q::qs => do
    let (f,u) ← select h (some x) q
    let (fs,t) ← gather u x qs
    pure (f::fs,t)

inductive Gathered (x : Nat) : Store → List Probe → List Nat → Store → Prop
  | nil : Gathered x h [] [] h
  | next : Selected h (some x) q f u → Gathered x u qs fs z →
      Gathered x h (q::qs) (f::fs) z

theorem gather_iff {h x qs fs z} : gather h x qs = some (fs,z) ↔ Gathered x h qs fs z := by
  constructor
  · induction qs generalizing h fs with
    | nil => intro ok;cases ok;exact .nil
    | cons q qs ih =>
      intro ok
      obtain ⟨⟨f,t⟩,sel,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,rest,done⟩ := unpack ok
      cases done
      exact .next (select_iff.mp sel) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next sel _ ih => exact repack (select_iff.mpr sel) (repack ih rfl)

theorem Gathered.count {h x qs fs z} (ok : Gathered x h qs fs z) : fs.length = qs.length := by
  induction ok with
  | nil => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.SmClassMembers
