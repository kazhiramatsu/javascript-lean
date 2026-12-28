import Test262IteratorFillResizeRun

/-!
Bind source chunks to complete helper definitions and complete loops.
All typed array constructors and both byte orders use the same proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFillResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open TypedArrayWrite (Layout)
open IteratorResizeEdit (fixed gather gathered Gathered)


def verify (xs : List Case) := !xs.isEmpty && xs.all Case.check

structure Passed (xs : List Case) : Prop where
  nonempty : xs ≠ []
  loop : ∀ c ∈ xs, ∀ le enabled, TypedArrayFamily.Visits (Complete c le)
    (ForOf.Resize.constructors enabled)

theorem sound {xs : List Case} (ok : verify xs = true) : Passed xs := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun c member le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  · rw [empty] at ok
    cases ok.1
  · intro e _
    exact complete (ok.2 c member) le e

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts xs, LexedWith lexAll strict effective ts ∧ parse ts = some xs ∧ Passed xs

theorem passBoth {src header body : String} {ts : Tokens} {xs : List Case}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some xs)
    (checked : verify xs = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,xs,lexedWith lexAll bind comment lex mode,parsed,sound checked⟩

namespace Staged
open IteratorFragments (Spells Chunk)

def pieces (xs : List Case) := Piece.helpers :: xs.map Piece.loop

structure Certificate (s : String) where
  tree : Chunk read true s
  cases : List Case
  exactList : tree.items = pieces cases
  tested : verify cases = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source cases, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true (pieces cases) source ∧ Passed cases

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (mode : Bool) : Pass mode (script mode src) := by
  have links := cert.tree.source
  rw [cert.exactList] at links
  exact ⟨pre,source,_,congrArg (script mode) bind,comment,links,sound cert.tested⟩

end Staged
end JsProof.Test262.IteratorFillResize
