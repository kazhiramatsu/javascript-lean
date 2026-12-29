import Test262TypedRABLocateSyntax

/-!
The iterator binding and floor(i / 2) write rules apply unchanged.
Reattach every assertion mode in source order. A declaration, a resize
and the expansion of a fill loop never consume an assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)

def modes : List Piece → List Bool
  | [] => []
  | ⟨.command (.observe _),expected⟩ :: xs => expected :: modes xs
  | _ :: xs => modes xs

def attach : IteratorLocate.Steps → List Bool → Option (List (Action Query))
  | [], [] => some []
  | .mutate m :: tail, signs => do
    return .mutate m :: (← attach tail signs)
  | .observe q :: tail, sign :: rest => do
    return .observe ⟨q,sign⟩ :: (← attach tail rest)
  | _,_ => none

inductive Attached : IteratorLocate.Steps → List Bool → List (Action Query) → Prop
  | finish : Attached [] [] []
  | change : Attached tail signs xs → Attached (.mutate m :: tail) signs (.mutate m :: xs)
  | observe : Attached tail rest xs →
      Attached (.observe q :: tail) (sign :: rest) (.observe ⟨q,sign⟩ :: xs)

theorem attached {xs : IteratorLocate.Steps} {signs : List Bool} {ys : List (Action Query)}
    (ok : attach xs signs = some ys) : Attached xs signs ys := by
  induction xs generalizing signs ys with
  | nil => cases signs <;> cases ok; exact .finish
  | cons x xs ih =>
    cases x with
    | mutate m =>
      obtain ⟨_,rest,eq⟩ := unpack ok
      cases eq
      exact .change (ih rest)
    | observe q =>
      cases signs with
      | nil => cases ok
      | cons sign tail =>
        obtain ⟨_,rest,eq⟩ := unpack ok
        cases eq
        exact .observe (ih rest)

def grouped (items : List Piece) : Option Script := do
  let p ← IteratorLocate.grouped (items.map Piece.raw)
  return ⟨p.setup,← attach p.actions (modes items)⟩

def Bound (items : List Piece) (p : Script) : Prop :=
  ∃ rest steps, items.map Piece.raw = .setup p.setup :: rest ∧
    IteratorLocate.Linked [] rest steps ∧ Attached steps (modes items) p.actions

theorem grouped_sound {items : List Piece} {p : Script} (ok : grouped items = some p) :
    Bound items p := by
  obtain ⟨layout,parsed,tail⟩ := unpack ok
  obtain ⟨_,tags,eq⟩ := unpack tail
  cases eq
  obtain ⟨rest,setup,commands⟩ := IteratorLocate.grouped_sound parsed
  exact ⟨rest,_,setup,commands,attached tags⟩

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 512 t)
end JsProof.Test262.TypedRABLocate
