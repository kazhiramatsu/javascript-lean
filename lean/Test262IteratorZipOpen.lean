import Test262IteratorZipOpenRun
import Test262IteratorZipOpenPadding
import Test262Reflexivity

/-!
Source-bound acquisition and exception order. Success requires a
supported completion and an exact trace for every loop element. In
particular a getter throwing during close can never hide a bad receiver
assertion or an unsupported operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto answer log stuck)
open IteratorDraft (ctor arrayProto valuesId)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def verify (p : Program) := p.probes.all (check p.subjects)

def Passed (p : Program) : Prop := ∀ q ∈ p.probes, Observed p.subjects q

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Values.checked_all] at ok
  exact fun q mem => observed (ok q mem)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IteratorZipOpen
