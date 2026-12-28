import Test262KeyedValidCompact

/-!
A binary tree retains every boundary byte. Each right subtree has a
leading line feed. Only the first leaf lacks a mandatory separator.
Every internal edge carries one exact concatenation of two literals.
The tree has no empty branch and requires no reassociation theorem.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Chunks
open Compact (Piece Pattern)

def start (initial : Bool) (s : String) := if initial then s else "\n" ++ s

def concat (a b : String) := a ++ b

inductive Spells : Bool → List String → String → Prop
  | atom (initial : Bool) (s : String) : Spells initial [s] (start initial s)
  | pair : Spells initial xs a → Spells false ys b → Spells initial (xs ++ ys) (concat a b)

theorem nonempty {initial : Bool} {xs : List String} {s : String} (h : Spells initial xs s) :
    xs ≠ [] := by
  induction h with
  | atom => intro eq;cases eq
  | pair _ _ ih _ => exact List.append_ne_nil_of_left_ne_nil ih _

structure Chunk (initial : Bool) (s : String) where
  pieces : List Piece
  source : Spells initial (pieces.map Piece.raw) s

def formattedAt (s : String) (p : Pattern) (safe : p.safe = true) (eq : p.text = s) : Piece :=
  ⟨s,p.item,by rw [← eq];exact .formatted p safe⟩

def single (initial : Bool) (s : String) (p : Piece) (ok : start initial p.raw = s) :
    Chunk initial s :=
  ⟨[p],by rw [← ok];exact .atom initial p.raw⟩

def pair (initial : Bool) (a b s : String) (l : Chunk initial a) (r : Chunk false b)
    (ok : concat a b = s) : Chunk initial s :=
  ⟨l.pieces ++ r.pieces,by rw [← ok,List.map_append];exact .pair l.source r.source⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body parts, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Spells true parts body ∧ ∀ choose, Compact.Checked choose [] false parts

theorem passBoth {src header body : String} (tree : Chunk true body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (checked : Segments.check [] false (tree.pieces.map Piece.item) = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,body,_,congrArg (script mode) bind,comment,tree.source,Compact.verified checked⟩

end Chunks
end JsProof.Test262.KeyedValid
