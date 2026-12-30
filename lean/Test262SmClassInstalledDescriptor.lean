import Test262SmClassInstalledEffects

/-!
Re-evaluate the constructor prototype or allocate a fresh object before each check for the absence of a static class member. Own descriptor reflection materializes a new object and leaves all earlier objects intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

def missing (h : Store) (i : Nat) (s : Slot) : Option Unit := do
  let o ← h.node i
  guard (o.own (key s.label)).isNone

def Missing (h : Store) (i : Nat) (s : Slot) :=
  ∃ o, h.node i = some o ∧ o.own (key s.label) = none ∧
    IntrinsicOwn.getOwnDescriptor h i 0 (key s.label) = some (.normal .undef,h)

theorem missing_iff {h i s} : missing h i s = some () ↔ Missing h i s := by
  constructor
  · intro ok
    obtain ⟨o,node,gone⟩ := unpack ok
    cases own : o.own (key s.label) with
    | none => exact ⟨o,node,own,IntrinsicOwn.missing node own⟩
    | some _ => rw [own] at gone;cases gone
  · rintro ⟨o,node,gone,_⟩
    refine repack node ?_
    rw [gone];rfl

def parentTest (h : Store) (c : Nat) (s : Slot) : Option Unit :=
  if s = .method then do
    let p ← h.node (s.target c)
    guard (decide (p.prototype = some 0))
  else some ()

def prior (code : Code) (c : Nat) (h : Store) (s : Slot) : Option Store := do
  if s.shared then
    let (x,t) ← construct code h c
    let () ← missing t x s
    return t
  let () ← verify h c "prototype" (.object (s.target c))
  let () ← parentTest h c s
  pure h

def Prior (code : Code) (c : Nat) (h : Store) (s : Slot) (t : Store) : Prop :=
  if s.shared then ∃ x, Constructed code h c x t ∧ Missing t x s
  else Indexed.read h c (key "prototype") = some (.object (s.target c)) ∧
    (s = .method → ∃ p, h.node (s.target c) = some p ∧ p.prototype = some 0) ∧ t = h

theorem prior_iff {code c h s t} : prior code c h s = some t ↔ Prior code c h s t := by
  unfold prior Prior
  cases stat : s.shared with
  | true =>
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,made,ok⟩ := unpack ok
      obtain ⟨⟨⟩,gone,done⟩ := unpack ok
      cases done
      exact ⟨x,construct_iff.mp made,missing_iff.mp gone⟩
    · rintro ⟨_,made,gone⟩
      exact repack (construct_iff.mpr made) (repack (missing_iff.mpr gone) rfl)
  | false =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,prot,ok⟩ := unpack ok
      obtain ⟨⟨⟩,extra,done⟩ := unpack ok
      cases done
      refine ⟨verify_iff.mp prot,?_,rfl⟩
      intro isMethod
      rw [parentTest,ite_eq_left isMethod] at extra
      obtain ⟨p,node,yes⟩ := unpack extra
      exact ⟨_,node,of_decide_eq_true (guarded yes)⟩
    · rintro ⟨prot,extra,rfl⟩
      refine repack (verify_iff.mpr prot) (repack (x:=()) ?_ rfl)
      by_cases method : s = .method
      · obtain ⟨_,node,yes⟩ := extra method
        rw [parentTest,ite_eq_left method]
        exact repack node (held (decide_eq_true yes))
      · rw [parentTest,ite_eq_right method]

def descriptorOf (h : Store) (c : Nat) (s : Slot) : Option (Nat × Store) := do
  let o ← h.node (s.target c)
  let d ← o.own (key s.label)
  pure (h.allocate (IntrinsicOwn.materialize 0 d))

def DescriptorOf (h : Store) (c : Nat) (s : Slot) (j : Nat) (t : Store) :=
  ∃ o d, h.node (s.target c) = some o ∧ o.own (key s.label) = some d ∧
    IntrinsicOwn.getOwnDescriptor h (s.target c) 0 (key s.label) = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t 0 j d

theorem descriptor_iff {h c s j t} :
    descriptorOf h c s = some (j,t) ↔ DescriptorOf h c s j t := by
  constructor
  · intro ok
    obtain ⟨o,node,a⟩ := unpack ok
    obtain ⟨d,own,done⟩ := unpack a
    cases done
    refine ⟨_,_,node,own,?_,IntrinsicOwn.created h 0 d⟩
    rw [IntrinsicOwn.getOwnDescriptor,node]
    change some (IntrinsicOwn.fromDescriptor h 0 (o.own _)) = _
    rw [own];rfl
  · rintro ⟨o,d,node,own,read,_⟩
    rw [IntrinsicOwn.getOwnDescriptor,node] at read
    change some (IntrinsicOwn.fromDescriptor h 0 (o.own _)) = _ at read
    rw [own] at read
    change some (.normal (.object h.nodes.length),(h.allocate (IntrinsicOwn.materialize 0 d)).2) =
      some ((.normal (.object j) : Objects.Completion V),t) at read
    cases read
    exact repack node (repack own rfl)

end JsProof.Test262.SmClassInstalled
