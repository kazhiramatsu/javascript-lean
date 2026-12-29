import Test262TypedImmutableCreateObserve
import Test262TypedImmutableGate
import Test262IteratorFragments

/-!
Bundle the ordinary helper selection, transfer witness and exact
static frames together. The second from call starts with the previous
receiver, target and heap after resetting only the local log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrays.Immutable.Machine (Pending Reaches pause)
open TypedArrays.Static (Ops Context Route Frame)
open TypedArrays.Species (number)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)

open TypedImmutableGate (selected selection full)
open IteratorFragments (Spells Chunk)

def verify : Program → Bool
  | .ofItems events => decide (logOf pair = some events)
  | .from d xs ys => decide (logOf one = some xs ∧ logOf (exhausted d) = some ys)

def CallsChecked (e : Element) : Program → Prop
  | .ofItems events => ∀ d, Failed e d ofItems (point {}) pair events
  | .from d xs ys =>
    Failed e d (via 6) (point {}) one xs ∧
    Failed e d (via 7) (clear one.heap) (exhausted d) ys ∧
    (exhausted d).heap.extra.pending = [(18,d.spare)]

def Ran (p : Program) (e : Element) : Prop :=
  Transferred (start e) (destination e) (full e 2 0) (full e 2 1) 2 ∧ CallsChecked e p

def Passed (p : Program) :=
  ∀ (flags : Features), flags.immutable = true → selected flags = [.immutable] ∧
    ∀ enabled, Visits (Ran p) (Family.all.elements enabled)

set_option exponentiation.threshold 4096
theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  intro flags yes
  refine ⟨selection yes,fun _ => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  refine ⟨supply e,?_⟩
  cases p with
  | ofItems events =>
    have recorded : logOf pair = some events := of_decide_eq_true ok
    exact fun d => failed (items _ _ d) rfl (Nat.le_refl _) recorded
  | «from» d xs ys =>
    have logs : logOf one = some xs ∧ logOf (exhausted d) = some ys := of_decide_eq_true ok
    exact ⟨failed (like _ _ d) rfl (Nat.le_succ _) logs.1,
      failed (drained _ _ d) rfl (Nat.le_succ _) logs.2,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

namespace Staged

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
end JsProof.Test262.TypedImmutableCreate
