import Test262ArrayJoinNumbersRead
import Test262IteratorFragments

/-!
All per-row arithmetic evidence remains tied to the source chunks.
In particular the rows and query lists cannot be substituted by an
external search procedure after the expressions have been reduced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def afterLoop : List Piece → Bool
  | [.done] => true
  | .query _::xs => afterLoop xs
  | _ => false

def beforeLoop : List Piece → Bool
  | .loop::xs => afterLoop xs
  | .row _::xs => beforeLoop xs
  | _ => false

def shape : List Piece → Bool
  | .start::xs => beforeLoop xs
  | _ => false

def rows : List Piece → List Row
  | [] => []
  | x::xs => match x with
    | .row r => r :: rows xs
    | _ => rows xs

def queries : List Piece → List Query
  | [] => []
  | x::xs => match x with
    | .query q => q :: queries xs
    | _ => queries xs

def grouped (ps : List Piece) : Option Program :=
  if shape ps then some ⟨rows ps,queries ps⟩ else none

theorem in_source {ps : List Piece} {r} (mem : r ∈ rows ps) : Piece.row r ∈ ps := by
  induction ps with
  | nil => cases mem
  | cons x xs ih =>
    cases x with
    | row y =>
      change r ∈ y::rows xs at mem
      cases mem with
      | head => exact .head _
      | tail _ rest => exact .tail _ (ih rest)
    | _ => exact .tail _ (ih mem)

theorem all_rows {ps p s} (source : IteratorFragments.Spells readPiece true ps s)
    (parse : grouped ps = some p) : ∀ r ∈ p.rows, Valid r := by
  rw [grouped] at parse
  split at parse
  next =>
    cases parse
    intro r mem
    obtain ⟨_,ok⟩ := source.checked _ (in_source mem)
    exact read_row ok
  next => cases parse

end JsProof.Test262.ArrayJoinNumbers
