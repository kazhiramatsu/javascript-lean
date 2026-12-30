import Test262GroupedRefExecute

/-!
Every grouping depth preserves both the initial absence of the name and the post-deletion state. Repeated parentheses do not turn a strict unqualified delete into a legal expression.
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

def approved (strict : Bool) (p : Program) := (checked strict p).isSome

theorem approved_iff {strict : Bool} {p} : approved strict p = true ↔ ∃ w, Passed strict p w := by
  unfold approved
  constructor
  · intro test
    cases hit : checked strict p with
    | none => rw [hit] at test; cases test
    | some w => exact ⟨_,checked_iff.mp hit⟩
  · rintro ⟨w,ok⟩
    rw [checked_iff.mpr ok]; rfl

theorem unique {strict p h t} (a : Passed strict p h) (b : Passed strict p t) : h = t :=
  Option.some.inj ((checked_iff.mpr a).symm.trans (checked_iff.mpr b))

theorem bare (d : Nat) :
    Passed false (.bare d true) initial ∧ approved true (.bare d true) = false := by
  refine ⟨⟨rfl,?_⟩,rfl⟩
  rw [parens,preserves]
  exact Deletion.run_iff.mp rfl

def before := prepared.getD initial
def after (strict : Bool) := (install strict before).getD initial

theorem state (strict : Bool) :
    prepared = some before ∧ install strict before = some (after strict) ∧
    unresolved strict before = some (.normal none,before) ∧
    AssignmentVariable.read strict "object" (after strict) =
      some (.normal (.object before.nodes.length),after strict) ∧
    (after strict).node before.nodes.length =
      some {prototype := some ObjectBox.Brand.ordinary.prototype} := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem member (strict : Bool) (d : Nat) :
    dropRef strict (after strict) (parens d .member) = some (.normal true,after strict) ∧
    readType strict (after strict) (parens d .member) = some (str "undefined",after strict) := by
  rw [parens,dropRef,preserves,reads]
  cases strict <;> exact ⟨rfl,rfl⟩

theorem all_depths (strict : Bool) (d1 d2 d3 : Nat) :
    Passed strict (.checks d1 (ascii "undefined") d2 true d3 (ascii "undefined")) (after strict) := by
  obtain ⟨hoist,assign,resolve,_⟩ := state strict
  exact ⟨before,before,after strict,after strict,
    AssignmentVariable.prepare_iff.mp hoist,
    absent (Objects.Compound.Env.resolve_iff.mp resolve) d1,assign,
    Deletion.run_iff.mp (member strict d2).1,(member strict d3).2⟩

end JsProof.Test262.GroupedRef
