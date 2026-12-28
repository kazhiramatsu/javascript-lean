import Test262IteratorCellsCompare

/-!
GetMethod on primitive strings and ordinary object inputs share
the same iterator-record machine after acquiring the iterator.
The second array-like in the compareArray form has a separate identity
but starts in the first call's heap. The arrow map checks HasProperty
and performs ArraySpeciesCreate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

abbrev End := ArrayFrom.End State

def context (owner : ObjectId) (boxed : Bool) (mapper : V := .undef) : ArrayFrom.Context where
  constructor := .object (if boxed then Id.objectCtor else Id.arrayCtor)
  items := .object owner
  symbol := Symbols.Constant.iterator.id
  mapper

def Program.chars : Program → Option Text
  | .direct (.text s) .. => some s
  | _ => none

def Program.objectCtor : Program → Bool
  | .boxed .. => true
  | _ => false

def Program.mapper : Program → V
  | .failed _ => .object Id.throwFn
  | _ => .undef

def Program.contextOf (p : Program) := context Id.source p.objectCtor p.mapper

def Program.copy (p : Program) (h : Memory) : Option End :=
  match p.chars with
  | some s => ArrayFrom.TextSource.run (ops invoke false) box (.object Id.arrayCtor)
      Symbols.Constant.iterator.id 64 h s
  | none => ArrayFrom.run p.contextOf (ops invoke p.objectCtor) 64 h .start

def Copied (p : Program) (h : Memory) (z : End) : Prop :=
  match p.chars with
  | some s => ArrayFrom.TextSource.Steps (ops invoke false) box (.object Id.arrayCtor)
      Symbols.Constant.iterator.id h s z
  | none => ArrayFrom.Runs p.contextOf (ops invoke p.objectCtor) h .start z

def again (h : Memory) := ArrayFrom.run (context Id.repeated false) (ops invoke false) 64 h .start

def repeatMap (h : Memory) (n : Nat) (v : Datum) (ys : Elements) : Option Memory := do
  let ⟨.complete,.normal (.object j),u⟩ ← again h | none
  guard (!u.extra.bad && filled u j n)
  let (k,t) ← applyMap u j v
  guard (!t.extra.bad && atLength t k n ys)
  return t

def Repeated (h : Memory) (n : Nat) (v : Datum) (ys : Elements) (t : Memory) : Prop :=
  ∃ j u k, ArrayFrom.Runs (context Id.repeated false) (ops invoke false) h .start
    ⟨.complete,.normal (.object j),u⟩ ∧ u.extra.bad = false ∧
    (∃ o, u.node j = some o ∧ ∀ r, r < n → o.own (indexKey r) = some (.fresh .undef)) ∧
    (∃ trail, ArrayCallback.Executes (callback v) u (request j) trail ∧
      trail.result = .normal (.object k) ∧ trail.heap = t) ∧
    t.extra.bad = false ∧ atLength t k n ys = true

theorem copied {p : Program} {h z} (ok : p.copy h = some z) : Copied p h z := by
  unfold Program.copy at ok
  unfold Copied
  cases raw : p.chars with
  | some s => rw [raw] at ok;exact ArrayFrom.TextSource.sound ok
  | none => rw [raw] at ok;exact ArrayFrom.sound ok

theorem Copied.unique {p h z other} (first : Copied p h z) (second : Copied p h other) :
    z = other := by
  unfold Copied at first second
  cases raw : p.chars with
  | some => rw [raw] at first second;exact ArrayFrom.TextSource.Steps.unique first second
  | none => rw [raw] at first second;exact ArrayFrom.Runs.unique first second

theorem repeated {h n v ys t} (ok : repeatMap h n v ys = some t) :
    Repeated h n v ys t := by
  obtain ⟨⟨phase,status,u⟩,ran,rest⟩ := unpack ok
  cases phase <;> try contradiction
  cases status with
  | normal val =>
    cases val with
    | object j =>
      obtain ⟨_,present,rest⟩ := unpack rest
      obtain ⟨⟨k,t'⟩,called,rest⟩ := unpack rest
      obtain ⟨_,after,done⟩ := unpack rest
      have first : (!u.extra.bad && filled u j n) = true := guarded present
      have last : (!t'.extra.bad && atLength t' k n ys) = true := guarded after
      rw [Bool.and_eq_true,Bool.not_eq_true'] at first last
      cases done
      exact ⟨j,u,k,ArrayFrom.sound ran,first.1,dense first.2,mapped called,last⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorCells
