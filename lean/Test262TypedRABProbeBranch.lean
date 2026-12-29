import Test262TypedRABProbeRead

/-!
Bridge the common read trace to the internal-length typed algorithms
(§§23.2.3.16–17 and 20). The initial ValidateTypedArray witnesses use
the old buffer. Conversion operates on the actual argument object. Its
returned heap selects the storage seen by each probe. Array-style
length lookup is absent from the resulting typed execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

open IteratorSearch (Physical Searched)
open TypedRABCallback (validated)

def convert (a : Edit) (h : Memory) : Objects.Completion (Option ArraySearch.Offset) × Memory :=
  match a.convert h (.object argument) with
  | some (result,t) => (result.map some,t)
  | none => (.typeError,h)

theorem coerced (a : Edit) :
    convert a start = (.normal (some (ArraySearch.truncate a.value)),update start) := by
  rw [convert,IteratorSearch.change]; rfl

def dispatch (m : Method) (r : Region) (e : Element) (b : Block) : Prop :=
  let method := TypedRABLocate.method (.search m none none .undef)
  TypedRange.Lookup method.key method ⟨e,r.offset*e.bytes,r.count⟩ (.live b.size)

theorem dispatched (m : Method) (r : Region) (e : Element) (b : Block) : dispatch m r e b :=
  TypedRABLocate.lookup (.search m none none .undef) _ _

def select (h : Memory) (before after : Block) := if h.extra.resized then after else before

def input (c : Case) (e : Element) (le : Bool) (before after : Block)
    (last : Bool) : Input Memory :=
  ⟨(c.assertion last).method,(c.request (format e).big last).needle,
    fun h => (c.region.record e (select h before after)).length,
    fun h => if last then convert c.change h
      else (.normal (c.fromIndex.map ArraySearch.truncate),h),
    fun h => concrete c.region e le (select h before after)⟩

def backing (c : Case) (e : Element) : Backing Memory State :=
  ⟨fun _ => c.ops (format e).big,id,owner⟩

def Answer (c : Case) (e : Element) (le : Bool) (before after : Block) (last : Bool) :=
  dispatch (c.assertion last).method c.region e before ∧
  Invoked (backing c e) (input c e le before after last) start
    (.normal (.primitive (c.assertion last).expected),entry last)

variable {c : Case} {e : Element} {le last : Bool} {before after : Block}
  {l r trail : Trail State}

theorem length_eq (p : Physical c e le before after l r) :
    (c.region.record e before).length = some c.size := by
  have live := p.bounds.live
  have exact := p.extents.2.2.1
  cases h : (c.region.record e before).length with
  | none =>
    rw [h] at exact
    exact False.elim ((Nat.ne_of_gt live) exact.symm)
  | some k =>
    rw [h] at exact
    exact congrArg some exact

theorem converted (c : Case) (e : Element) (le : Bool) (before after : Block) (last : Bool) :
    (input c e le before after last).convert start =
      (.normal ((c.position last).map ArraySearch.truncate),entry last) := by
  cases last
  · rfl
  · exact coerced c.change

theorem seen (trace : Searched c e le last (select (entry last) before after) trail) :
    TypedArrays.Search.SnapshotOf (c.selection (format e).big last) (entry last)
      ((input c e le before after last).read (entry last)) := by
  intro j valid
  have observed := trace.stable j valid
  rw [IteratorSearch.observe,TypedRABLocate.matching] at observed
  exact observed

theorem answer (p : Physical c e le before after l r)
    (trace : Searched c e le last (select (entry last) before after) trail) :
    Answer c e le before after last := by
  have len := length_eq p
  have pos := p.bounds.live
  refine ⟨dispatched ..,?_⟩
  let a := c.assertion last
  let q := c.selection (format e).big last
  obtain ⟨k,h⟩ : ∃ k, c.size = k+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨index,out,expected⟩ : ∃ i, trail.result = .normal i ∧
      ArraySearch.answer a.method i = .primitive a.expected := by
    have eq := trace.result
    cases eqn : trail.result with
    | normal i => rw [eqn] at eq;exact ⟨i,rfl,Objects.Completion.normal.inj eq⟩
    | typeError | throwValue => rw [eqn] at eq;cases eq
  have matched : Matched q (entry last)
      ((input c e le before after last).read (entry last)) index :=
    ⟨seen trace,trail,trace.traversal,out,trace.heap⟩
  have size : (input c e le before after last).length start = some (k+1) := by
    rw [← h]
    exact len
  rw [← expected]
  refine Invoked.searched size (converted ..) ?_
  rw [← h]
  exact matched
end JsProof.Test262.TypedRABProbe
