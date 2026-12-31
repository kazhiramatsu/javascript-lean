import Test262SmTypedDetachRead

/-!
Allocate the literal with the ordinary array prototype and drain its @@iterator. Require that every collected value equals the corresponding input. For either native byte order, retain the whole typed write history and every admitted encoding of each lane.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedInput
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
open TypedChangeInvalid (Method)

open Values (Datum)
open TypedArrays (Element)
open Objects.Iteration
open SmSuperSpread (Allocated Spread initial)
open TypedColumn (ready normalize Built witness image)

def request (e : Element) (xs : List Datum) :=
  ((TypedColumn.input false xs).sample e).request

def layout (e : Element) (xs : List Datum) :=
  (request e xs).layout e .passthrough

def width (e : Element) (xs : List Datum) :=
  (request e xs).capacity e

theorem image_record (e : Element) (xs : List Datum) (le pick log) :
    (image false xs e .passthrough le pick log).record =
      (layout e xs).record (.live (width e xs)) := rfl

def prepare (e : Element) (xs : List Datum) : Option (List Datum) := do
  let (i,h) ← SmSuperSpread.array initial (xs.map Value.primitive)
  let (vs,_) ← SmSuperSpread.spread h i xs.length
  guard (decide (vs = xs.map Value.primitive))
  guard (ready false xs e)
  normalize e xs

structure Prepared (e : Element) (xs ys : List Datum) : Prop where
  literal : ∃ i h t, Allocated initial (xs.map Value.primitive) i h ∧
    Spread h i xs.length (xs.map Value.primitive) t
  sizes : ready false xs e = true
  writes : ∀ le, ∃ log, Built false xs ys e .passthrough le log

theorem prepare_iff {e xs ys} : prepare e xs = some ys ↔ Prepared e xs ys := by
  constructor
  · intro ok
    obtain ⟨⟨i,h⟩,alloc,ok⟩ := unpack ok
    obtain ⟨⟨vs,t⟩,spread,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,valid,decoded⟩ := unpack ok
    have eq : vs = xs.map Value.primitive := of_decide_eq_true (guarded same)
    cases eq
    refine ⟨⟨i,h,t,SmSuperSpread.array_iff.mp alloc,SmSuperSpread.spread_iff.mp spread⟩,
      guarded valid,fun le => TypedColumn.built (flags:=⟨false,false,false⟩)
        (guarded valid) decoded (fun _ => rfl) ?_ le⟩
    exact .head _
  · intro ok
    obtain ⟨i,h,t,alloc,steps⟩ := ok.literal
    obtain ⟨_,built⟩ := ok.writes false
    refine repack (SmSuperSpread.array_iff.mpr alloc)
      (repack (SmSuperSpread.spread_iff.mpr steps)
        (repack (x:=()) ?_ (repack (x:=()) ?_ (TypedColumn.normalize_iff.mpr built.normalized))))
    · rw [decide_eq_true (Eq.refl _)]
      rfl
    · rw [ok.sizes]
      rfl

theorem Prepared.read {e xs ys} (ok : Prepared e xs ys) (le : Bool) :
    ∃ log, Built false xs ys e .passthrough le log ∧ DataViews.Admits DataViews.Update.word log ∧
      ∀ pick, DataViews.Admits pick log → ∀ i y, ByteConversions.atIndex ys i = some y →
        (image false xs e .passthrough le pick log).value i = .primitive y := by
  obtain ⟨log,b⟩ := ok.writes le
  exact ⟨_,b,b.admits,fun _ allowed _ _ hit => b.read allowed hit⟩

end JsProof.Test262.SmTypedInput
