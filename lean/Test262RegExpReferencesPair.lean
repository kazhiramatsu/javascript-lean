import Test262RegExpReferencesLiteral

/-! Evaluate both compareArray operands before either length check.
A plain-object comparison is intentionally a distinct observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open RegExpGroupView (ref Reference reference)

def compareRight (a : Operand) (i j : ObjectId) (h : World) : Bool :=
  match a with
  | .record _ =>
    match ref h j false with
    | some g => vacuous h g i
    | none => false
  | _ => agrees h j i

inductive ComparedRight (i j : ObjectId) (h : World) : Operand → Prop where
  | literal : Agrees h j i → ComparedRight i j h (.literal xs)
  | regexp : Agrees h j i → ComparedRight i j h (.regexp e)
  | record : Reference h j false g → Vacuous h g i → ComparedRight i j h (.record fs)

theorem right_done (ok : compareRight a i j h = true) : ComparedRight i j h a := by
  cases a with
  | literal => exact .literal (agreement ok)
  | regexp => exact .regexp (agreement ok)
  | record =>
    rw [compareRight] at ok
    split at ok
    next _ found => exact .record (reference found) (vacuity ok)
    next => cases ok

def pair (a : Operand) (b : RegExpMeasured.Expr) : Option World := do
  let (i,h) ← left initial a
  let (.object j,t) ← evaluate b h | none
  guard (compareRight a i j t)
  return t

def Compared (a : Operand) (b : RegExpMeasured.Expr) (t : World) :=
  ∃ i h j, Left initial a i h ∧ Evaluated b h (.object j) t ∧ ComparedRight i j t a

theorem paired (ok : pair a b = some t) : Compared a b t := by
  obtain ⟨⟨i,h⟩,first,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,second,rest⟩ := Assign.bind_some_iff.mp more
  cases v with
  | object j =>
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨i,h,j,left_done first,evaluated second,right_done (GeneratorMeta.guarded yes)⟩
  | primitive | symbol => cases rest

end JsProof.Test262.RegExpReferences
