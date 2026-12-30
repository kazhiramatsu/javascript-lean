import Test262GroupedRefReference

/-!
An unqualified delete is rejected before any evaluation in strict mode. The three-test script instantiates its var first, reads typeof on the missing reference, initializes the object, and carries the heap returned by deletion into the final read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GroupedRef
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)
open ObjectBox (World)
open AssignmentVariable (initial scope ctx)

inductive Program where
  | bare (depth : Nat) (deleted : Bool)
  | checks (first : Nat) (absent : Text) (second : Nat) (deleted : Bool)
      (third : Nat) (afterDelete : Text)
  deriving Repr, Lean.ToExpr

def parens (depth : Nat) (r : Ref) := nest depth (.reference r)

def declaration : AssignmentVariable.Command := .declare "object" none

def prepared := AssignmentVariable.prepare initial [declaration]

def install (strict : Bool) (h : World) : Option World :=
  let (obj,t) := ObjectBox.literalObject h []
  DeleteOrdinary.setVar strict t "object" obj

def checked (strict : Bool) : Program → Option World
  | .bare d b => do
    guard (!strict)
    let (.normal v,t) ← dropRef false initial (parens d .missing) | none
    guard (decide (v = b))
    pure t
  | .checks d1 x d2 b d3 y => do
    let h ← prepared
    let (first,t) ← readType strict h (parens d1 .missing)
    guard (decide (first = .primitive (.text x)))
    let u ← install strict t
    let (.normal v,w) ← dropRef strict u (parens d2 .member) | none
    guard (decide (v = b))
    let (last,z) ← readType strict w (parens d3 .member)
    guard (decide (last = .primitive (.text y)))
    pure z

def Passed (strict : Bool) (p : Program) (last : World) : Prop :=
  match p with
  | .bare d b =>
    strict = false ∧ (parens d .missing).operand.raw.Deleted false scope initial (.normal b,last)
  | .checks d1 x d2 b d3 y =>
    ∃ h t u w,
      AssignmentVariable.Instantiates initial [declaration] h ∧
      readType strict h (parens d1 .missing) = some (.primitive (.text x),t) ∧
      install strict t = some u ∧
      (parens d2 .member).operand.raw.Deleted strict scope u (.normal b,w) ∧
      readType strict w (parens d3 .member) = some (.primitive (.text y),last)

open GeneratorMeta (unpack repack)

theorem checked_iff {strict p t} : checked strict p = some t ↔ Passed strict p t := by
  cases p with
  | bare d b =>
    cases strict with
    | true =>
      constructor
      · intro e; cases e
      · intro e; cases e.1
    | false =>
      constructor
      · intro e
        rw [checked] at e
        obtain ⟨_,_,e⟩ := unpack e
        obtain ⟨⟨c,u⟩,run,e⟩ := unpack e
        cases c with
        | normal a =>
          obtain ⟨_,same,e⟩ := unpack e
          have eq : a = b := (of_decide_eq_true (GeneratorMeta.guarded same))
          cases e; cases eq
          exact ⟨rfl,Deletion.run_iff.mp run⟩
        | _ => cases e
      · intro ok
        have got := Deletion.run_iff.mpr ok.2
        rw [checked]
        exact repack (x := ()) rfl (repack got (repack (CompoundAccess.require_eq rfl) rfl))
  | checks d1 x d2 b d3 y =>
    rw [checked]
    constructor
    · intro ok
      obtain ⟨h,entered,e⟩ := unpack ok
      obtain ⟨⟨v,a⟩,before,e⟩ := unpack e
      obtain ⟨_,same,e⟩ := unpack e
      have first : v = .primitive (.text x) := of_decide_eq_true (GeneratorMeta.guarded same)
      obtain ⟨u,bound,e⟩ := unpack e
      obtain ⟨⟨c,w⟩,gone,e⟩ := unpack e
      cases c with
      | normal b' =>
        obtain ⟨_,same,e⟩ := unpack e
        have middle : b' = b := of_decide_eq_true (GeneratorMeta.guarded same)
        obtain ⟨⟨last,z⟩,after,e⟩ := unpack e
        obtain ⟨_,same,e⟩ := unpack e
        have final : last = .primitive (.text y) := of_decide_eq_true (GeneratorMeta.guarded same)
        cases e; cases first; cases middle; cases final
        exact ⟨h,a,u,w,AssignmentVariable.prepare_iff.mp entered,before,bound,
          Deletion.run_iff.mp gone,after⟩
      | _ => cases e
    · rintro ⟨h,a,u,w,entered,before,bound,gone,after⟩
      refine repack (AssignmentVariable.prepare_iff.mpr entered) (repack before ?_)
      refine repack (CompoundAccess.require_eq rfl) (repack bound (repack (Deletion.run_iff.mpr gone) ?_))
      exact repack (CompoundAccess.require_eq rfl) (repack after (repack (CompoundAccess.require_eq rfl) rfl))

end JsProof.Test262.GroupedRef
