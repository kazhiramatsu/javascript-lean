import Test262ArrowTemplateDivision

/-!
All six calls must complete in order. A failing assertion interrupts
the Script. Failure at the fifth comparison cannot allocate the sixth
literal. Invalid arithmetic prefixes are outside this diagnostic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

structure Program where
  f1 : Arithmetic
  f2 : Arithmetic
  f3 : Arithmetic
  f4 : Arithmetic
  deriving Lean.ToExpr, Repr

def check (p : Program) := checked p.f1 && checked p.f2 && checked p.f3 && checked p.f4

def ArithmeticPass (p : Program) := Compared p.f1 ∧ Compared p.f2 ∧ Compared p.f3 ∧ Compared p.f4

theorem check_iff {p} : check p = true ↔ ArithmeticPass p := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨x,y⟩,z⟩,t⟩
    exact ⟨checked_iff.mp x,checked_iff.mp y,checked_iff.mp z,checked_iff.mp t⟩
  · rintro ⟨x,y,z,t⟩
    exact ⟨⟨⟨checked_iff.mpr x,checked_iff.mpr y⟩,checked_iff.mpr z⟩,checked_iff.mpr t⟩

inductive Outcome where
  | complete
  | mismatch5 (actual : Text)
  | mismatch6 (actual : Text)
  deriving Repr, DecidableEq

def Outcome.passed : Outcome → Nat
  | .complete => 6
  | .mismatch5 _ => 4
  | .mismatch6 _ => 5

def arrowResult (s : Text) : Option Text := do
  let (.primitive (.text out),_) ← (expression none).eval
    (one (.primitive (.text s))) ArrowBindings.initial | none
  pure out

theorem returns_default (s : Text) : arrowResult s = some s := rfl

def fifth (r : Render) (h : World) : Option (Text × World) := do
  let (s,t) ← readSource r close h
  pure (← arrowResult s,t)

def sixth (r : Render) (h : World) : Option (Text × World) := do
  let n ← NumberText.render (.ofNat 1)
  let (s,t) ← readSource r arrow h
  pure (← arrowResult (n ++ s),t)

set_option maxRecDepth 62000 in
theorem decimal_one : NumberText.render (.ofNat 1) = some [49] := by decide +kernel

theorem fifth_eq (r : Render) : fifth r initial = some (r close,first) :=
  repack (first_source r) (repack (returns_default _) rfl)

theorem sixth_eq (r : Render) : sixth r first = some (49 :: r arrow,second) :=
  repack decimal_one (repack (second_source r) (repack (returns_default _) rfl))

def execute (p : Program) (r : Render) : Option (Outcome × World) := do
  guard (check p)
  let (a,t) ← fifth r initial
  if a = close.pattern then
    let (b,u) ← sixth r t
    if b = 49 :: arrow.pattern then pure (.complete,u)
    else pure (.mismatch6 b,u)
  else pure (.mismatch5 a,t)

def Matching (r : Render) := r close = close.pattern ∧ r arrow = arrow.pattern

def suffixResult (r : Render) : Outcome × World :=
  if r close = close.pattern then
    if 49 :: r arrow = 49 :: arrow.pattern then (.complete,second)
    else (.mismatch6 (49 :: r arrow),second)
  else (.mismatch5 (r close),first)

theorem follows {p : Program} (ok : ArithmeticPass p) (r : Render) :
    execute p r = some (suffixResult r) := by
  refine repack (permit (check_iff.mpr ok)) (repack (fifth_eq r) ?_)
  dsimp only [suffixResult]
  by_cases same : r close = close.pattern
  · rw [ite_eq_left same,ite_eq_left same]
    refine repack (sixth_eq r) ?_
    dsimp only
    by_cases eq : 49 :: r arrow = 49 :: arrow.pattern
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    · rw [ite_eq_right eq,ite_eq_right eq]; rfl
  · rw [ite_eq_right same,ite_eq_right same];rfl

theorem complete_iff {p r h} :
    execute p r = some (.complete,h) ↔ ArithmeticPass p ∧ Matching r ∧ h = second := by
  constructor
  · intro ok
    have valid : ArithmeticPass p := by
      obtain ⟨_,valid,_⟩ := unpack ok
      exact check_iff.mp (allowed valid)
    rw [follows valid,suffixResult] at ok
    split at ok
    · rename_i yes
      split at ok
      · rename_i same
        cases ok
        exact ⟨valid,⟨yes,(List.cons.inj same).2⟩,rfl⟩
      · cases ok
    · cases ok
  · rintro ⟨valid,⟨x,y⟩,rfl⟩
    rw [follows valid,suffixResult,x,y,ite_eq_left rfl,ite_eq_left rfl]

theorem stop_fifth {p : Program} {r : Render}
    (ok : ArithmeticPass p) (changed : r close ≠ close.pattern) :
    execute p r = some (.mismatch5 (r close),first) := by
  rw [follows ok,suffixResult,ite_eq_right changed]

theorem stop_sixth {p : Program} {r : Render}
    (ok : ArithmeticPass p) (same : r close = close.pattern)
    (changed : r arrow ≠ arrow.pattern) :
    execute p r = some (.mismatch6 (49 :: r arrow),second) := by
  have ne : 49 :: r arrow ≠ 49 :: arrow.pattern := fun eq => changed (List.cons.inj eq).2
  rw [follows ok,suffixResult,ite_eq_left same,ite_eq_right ne]

end JsProof.Test262.ArrowTemplate
