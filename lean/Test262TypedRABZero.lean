import Test262TypedRABZeroRun
import Test262IteratorFragments

/-!
Account for both iteration spaces in the pinned helper order. The first
loop uses the constructor inherited from the source, the second installs
an own constructor for every ordered pair, including equal pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedSpecies (Memory resultId outputBuffer selection)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayFamily (Family)
open TypedArrays.Species (big)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrays.Window (Span Transfer Invoked)
open TypedArrayResize (format)
open IteratorFragments (Spells Chunk)
open TypedArrayFamily (Visits visits_iff)

structure Loop (own : Bool) (n : Nat) (it : Iteration) (le : Bool) (e k : Element) : Prop where
  clause : Ready it
  target : own = false → k = e
  sourceName : TypedGetter.Name e
  targetName : TypedGetter.Name k
  width : TypedGetter.Width e
  bytes : TypedGetter.Exact (n*e.bytes)
  auto : TypedArrays.Region.Constructed (input e n) 0 () (.ok (source e n),())
  property : (which own e k).own = own
  ctor : (which own e k).Applied
  throughEnd : ∃ t, Trace e k (which own e k) le n it.fill 0 (initial e n) t ∧
    t.size = 0 ∧ t.maximum = n*e.bytes

theorem loop {n it e k} (small : n ≤ 10) (ready : Ready it) (src : Numeric e)
    (dst : Numeric k) (own : Bool) (condition : own = false → k = e) (le : Bool) :
    Loop own n it le e k := by
  refine ⟨ready,condition,TypedGetter.named _,TypedGetter.named _,TypedGetter.width _,
    TypedGetter.exact_width (Nat.le_trans small (by decide)) _,made _ _,?_,Choice.applied _,
    trace src dst _ _ small ready.1 rfl (Nat.zero_add n)⟩
  cases own
  · rfl
  · unfold which
    by_cases same : k = e
    · rw [ite_eq_left rfl,ite_eq_left same];rfl
    · rw [ite_eq_left rfl,ite_eq_right same];rfl

def verify (p : Program) :=
  decide (p.n ≤ 10 ∧ Ready p.first ∧ Ready p.cross)

structure Passed (p : Program) : Prop where
  initial : TypedRABBound.Exact p.n
  original : ∀ le enabled, Visits (fun e => Loop false p.n p.first le e e)
    (Family.numeric.elements enabled)
  overrides : ∀ le enabled, Visits (fun e => Visits (Loop true p.n p.cross le e)
    (Family.numeric.elements enabled)) (Family.numeric.elements enabled)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨small,first,cross⟩ := of_decide_eq_true ok
  refine ⟨TypedRABBound.exact (Nat.le_trans small (by decide)),?_,?_⟩
  · exact fun le _ => visits_iff.mpr (fun _ mem =>
      loop small first (numeric mem) (numeric mem) false (fun _ => rfl) le)
  · exact fun le _ => visits_iff.mpr (fun _ src => visits_iff.mpr (fun _ dst =>
      loop small cross (numeric src) (numeric dst) true (fun no => by cases no) le))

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
end JsProof.Test262.TypedRABZero
