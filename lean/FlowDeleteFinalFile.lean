import FlowDeleteFinalSteps
import FlowDeleteLoop

/-!
The same acceptance judgment admits two specific heap programs and a
loop theorem quantified over every allowed receiver and array factory.
The comparison keeps that quantifier, even for an empty name list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Final
open Objects DeleteFinal Objects.Deletion.StrictLoop
open Values (Text)
open GeneratorMeta (flag)
open ObjectBox (State World)

def Walks (strict : Bool) (skip marker : Text) : Prop :=
  strict = true ∧ ∀ (h : World) i o, h.node i = some o → (names o).length ≤ Arrays.maxLength →
    ∀ factory : Arrays.Factory State, ∃ j t xs u,
      Loop.Snapshot factory CompoundAccess.plain skip h i o j t xs u ∧
      xs.length = (names o).length ∧
      ∀ x, x ∈ xs → x.result marker ≠ some (flag false)

theorem walks_iff {strict : Bool} {skip marker} :
    Walks strict skip marker ↔ Walked strict skip marker := by
  constructor
  · rintro ⟨mode,all⟩
    refine ⟨mode,?_⟩
    intro h i o found bound f
    obtain ⟨_,_,_,_,ran,complete⟩ := all h i o found bound f
    exact ⟨_,_,_,_,Loop.snapshot_iff.mp ran,complete⟩
  · rintro ⟨mode,all⟩
    refine ⟨mode,?_⟩
    intro h i o found bound f
    obtain ⟨_,_,_,_,ran,complete⟩ := all h i o found bound f
    exact ⟨_,_,_,_,Loop.snapshot_iff.mpr ran,complete⟩

def Accepted (strict : Bool) : DeleteFinal.Program → Prop
  | .prevent x y n => ∃ t, Evaluates (Prevent.init strict x y) (prevent strict n) t
  | .constructorLength => ∃ t, Evaluates Length.prepare (length strict) t
  | .names skip marker => Walks strict skip marker

theorem some_iff {α : Type} {res : Option α} {P : α → Prop}
    (eq : ∀ {t}, P t ↔ res = some t) :
    (∃ t, P t) ↔ res.isSome = true := by
  constructor
  · rintro ⟨_,ok⟩; rw [eq.mp ok]; rfl
  · intro ok
    cases seen : res with
    | some t => exact ⟨t,eq.mpr seen⟩
    | none => rw [seen] at ok; cases ok

theorem accepted_iff {strict p} : Accepted strict p ↔ Passed strict p := by
  cases p with
  | prevent x y n => exact (some_iff prevent_iff).trans (Prevent.checked _ _ _ _)
  | constructorLength => exact (some_iff length_iff).trans (Length.checked _)
  | names => exact walks_iff

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Accepted strict p

theorem pass_iff {strict src} : Pass strict src ↔ DeleteFinal.Pass strict src := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩; exact ⟨_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩; exact ⟨_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.DeleteComposition.Final
