import Test262TypedRABAtOperation

/-!
For object coercion, the original internal length determines the
relative position even after the resize. The actual Get uses the new
buffer. The two observable outcomes remain separate from validation
errors on a receiver that was already out of bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Relative (CheckedAt)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open IteratorAt (Context Shrink)
open IteratorStable (Setup Action Engine Mutation)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (validated)
open Assign (indexKey)
open IteratorFragments (Spells Chunk)

structure Ordered (c : Shrink) (le : Bool) (e : Element) : Prop where
  setup : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.initial*e.bytes)
  image : Image e le (IteratorStable.empty c.initial) (c.block e)
  lookup : Dispatched c.region e (c.block e)
  validatedEntry : let w := c.region.record e (c.block e)
                   validated w = .normal w ∧ w.length = some c.initial
  converted : Conversion.Exotic.Converts c.edit.methods Symbols.Constant.toPrimitive.id start
    (some .number) (.object argument) (.normal (.primitive (.number c.relative)),update start)
  index : DataViews.toIndex (.ofNat c.bytes) = .ok c.bytes
  resized : Resizable.Resize 0 (c.block e) c.bytes true (true,(c.context le e).after)
  branch : ∃ k, ArrayRange.index c.initial (ArraySearch.truncate c.relative) = some k ∧
    k < c.initial ∧ (c.context le e).size (update start) ≤ k ∧
    (c.context le e).ops.get (update start) owner (indexKey k) =
      some (.normal .undef,update start)
  call : CheckedAt (c.context le e).ops (c.region.record e (c.block e)).length
    start owner (.object argument) (.normal .undef,update start)
  helper : normalize .undef = some c.wanted

theorem ordered {c : Shrink} (ok : c.check = true) (le : Bool) (e : Element) : Ordered c le e := by
  have shared := IteratorAt.checked ok le e
  obtain ⟨k,pos,lt,_,read⟩ := shared.branch
  have present : (c.region.record e (c.block e)).length = some c.initial := by
    have total : (c.region.record e (c.block e)).length.getD 0 = c.initial := shared.captured
    cases size : (c.region.record e (c.block e)).length with
    | none =>
      rw [size] at total
      rw [← total] at lt
      exact False.elim (Nat.not_lt_zero k lt)
    | some n =>
      rw [size] at total
      exact congrArg some (show n = c.initial from total)
  refine ⟨shared.setup,shared.image,dispatch ..,⟨TypedSpeciesDefault.valid_result present,present⟩,
    shared.converted,shared.index,shared.resized,shared.branch,?_,?_⟩
  · rw [present,CheckedAt]
    exact Outcome.Follows.normal (IteratorSearch.change c.edit) (.inside pos lt read)
  · rw [IteratorAt.Shrink.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.2]
    rfl

def verify : Program → Bool
  | .calls xs => !xs.isEmpty && xs.all Shrink.check
  | .actions p => p.passes (engine p.setup.views)

def Passed : Program → Prop
  | .calls xs => xs ≠ [] ∧ ∀ c ∈ xs, ∀ le enabled,
      TypedArrayFamily.Visits (Ordered c le) (ForOf.Resize.constructors enabled)
  | .actions p => IteratorStable.Executed p (engine p.setup.views)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | actions => exact IteratorStable.executes ok
  | calls xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
    refine ⟨fun empty => ?_,fun c member le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
    · rw [empty] at ok;cases ok.1
    · intro e _
      exact ordered (ok.2 c member) le e

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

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
end JsProof.Test262.TypedRABAt
