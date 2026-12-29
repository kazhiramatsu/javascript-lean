import Test262ArraySparseExitRead
import Test262ArraySparseExitObserve

/-!
Initialized values use binary64 arithmetic outside the power operation.
A valid result certifies only the captures that this source actually uses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

def Start.begin (s : Start) (n : Number) := realm s n src plain []

def check (p : Program) : Option Memory := do
  let n ← p.init.size.resolve
  passed direct (p.init.begin n) src p.init.method p.checks

def verify (p : Program) := (check p).isSome

def Passed (p : Program) : Prop :=
  ∃ n t, p.init.size.Yields n ∧
    Performed direct (p.init.begin n) src p.init.method p.checks t

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases done : check p with
  | none => rw [verify,done] at ok;cases ok
  | some t =>
    obtain ⟨_,read,ran⟩ := unpack done
    exact ⟨_,t,Size.yields read,performed ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end JsProof.Test262.ArraySparseExit
