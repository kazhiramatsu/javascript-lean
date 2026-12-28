import Test262IteratorAtOrdered
import Test262IteratorAtTyped

/-!
The two helpers induce different observables. Script mode is fixed by
the original bytes. Every enabled constructor and byte order is covered.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def verify : Program → Bool
  | .calls xs => !xs.isEmpty && xs.all Shrink.check
  | .actions tape => run tape

def Passed : Program → Prop
  | .calls xs => xs ≠ [] ∧ ∀ c ∈ xs, ∀ le enabled,
      TypedArrayFamily.Visits (Ordered c le) (ForOf.Resize.constructors enabled)
  | .actions tape => IteratorStable.Executed tape (engine tape.setup.views)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | actions tape => exact completed ok
  | calls xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
    refine ⟨fun empty => ?_,fun c member le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
    · rw [empty] at ok;cases ok.1
    · intro e _
      exact checked (ok.2 c member) le e

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

namespace Staged
open IteratorFragments (Spells Chunk)

structure Certificate (s : String) where
  tree : Chunk read true s
  program : Program
  parsed : grouped tree.items = some program
  tested : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed,
    sound cert.tested⟩

end Staged
end JsProof.Test262.IteratorAt
