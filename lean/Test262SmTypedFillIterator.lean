import Test262SmTypedDetach
import Test262SmClassMembersSyntax

/-!
For a dense literal inaccessible from the loop body, keep iterator and client heaps in separate projections. Interleave each next result and its actual body effect. Both directions preserve every value, terminal step and client state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)
open Objects.Iteration
open SmSuperSpread (array array_iff Allocated spread spread_iff Spread start initial)

def traversal := Indexed.plain (S:=Unit) SmSuperSpread.layout

def drain (xs : List V) : Option Unit := do
  let (i,h) ← array initial xs
  let (vs,_) ← spread h i xs.length
  guard (decide (vs = xs))

def Literal (xs : List V) := ∃ i h t,
  Allocated initial xs i h ∧ Spread h i xs.length xs t

theorem drain_iff {xs} : drain xs = some () ↔ Literal xs := by
  constructor
  · intro ok
    obtain ⟨⟨i,h⟩,made,ok⟩ := unpack ok
    obtain ⟨⟨vs,t⟩,got,ok⟩ := unpack ok
    have same : vs = xs := of_decide_eq_true (guarded ok)
    cases same
    exact ⟨i,h,t,array_iff.mp made,spread_iff.mp got⟩
  · rintro ⟨i,h,t,made,step⟩
    refine repack (array_iff.mpr made) (repack (spread_iff.mpr step) ?_)
    dsimp only
    rw [decide_eq_true (Eq.refl _)]
    rfl

variable {α S : Type}
abbrev Body (α S : Type) := α → S → S → Prop

inductive Visits (f : Body α S) : List α → S → S → Prop where
  | done : Visits f [] s s
  | more : f x s u → Visits f xs u t → Visits f (x::xs) s t

inductive Loop (emit : α → V) (f : Body α S) :
    Indexed.World Unit → List α → S → Indexed.World Unit → S → Prop where
  | stop : Indexed.Step traversal w (j,t) →
      Indexed.read t.heap j IteratorResult.doneKey = some (flag true) → Loop emit f w [] s t s
  | step : Indexed.Step traversal w (j,t) →
      Indexed.read t.heap j IteratorResult.doneKey = some (flag false) →
      Indexed.read t.heap j IteratorResult.valueKey = some (emit x) →
      f x s u → Loop emit f t xs u z v → Loop emit f w (x::xs) s z v

theorem zip {f : Body α S} {emit : α → V} {w xs s z v}
    (got : Indexed.Collected traversal w (xs.map emit) z) (all : Visits f xs s v) :
    Loop emit f w xs s z v := by
  induction all generalizing w with
  | done =>
    cases got with
    | stop step endHit => exact .stop step endHit
  | more body _ ih =>
    cases got with
    | more step live value rest => exact .step step live value body (ih rest)

theorem unzip {f : Body α S} {emit : α → V} {w xs s z v}
    (ok : Loop emit f w xs s z v) :
    Indexed.Collected traversal w (xs.map emit) z ∧ Visits f xs s v := by
  induction ok with
  | stop step last => exact ⟨.stop step last,.done⟩
  | step step live value body _ ih => exact ⟨.more step live value ih.1,.more body ih.2⟩

def Completed (emit : α → V) (f : Body α S) (xs : List α) (s v : S) :=
  let vs := xs.map emit
  ∃ i h t, Allocated initial vs i h ∧ Spread h i vs.length vs t ∧
    Loop emit f (start h i) xs s t v

theorem completed_iff {emit : α → V} {f : Body α S} {xs s v} :
    Completed emit f xs s v ↔ Literal (xs.map emit) ∧ Visits f xs s v := by
  constructor
  · rintro ⟨i,h,t,made,steps,ok⟩
    exact ⟨⟨i,h,t,made,steps⟩,(unzip ok).2⟩
  · rintro ⟨⟨i,h,t,made,steps⟩,runs⟩
    exact ⟨i,h,t,made,steps,zip steps.steps runs⟩

end JsProof.Test262.SmTypedLoop
