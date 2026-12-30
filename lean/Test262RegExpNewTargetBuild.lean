import Test262RegExpNewTargetFlags

/-! Specialize the generic constructor to this projected world.
The @@match lookup and source slot selection precede the visible
getter. The later conversion reads the post-allocation heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)
open Objects.RegExpRecompile (finish Finished finished_iff)

def machine (p : Program) (x : Site) (h : World) : Machine := ⟨h,x.slots p⟩

def select (p : Program) (x : Site) (h : World) :=
  RegExpDispatch.Ran (ops p x) (RegExpInstantiate.flags (machine p x h)) .construct
    h x.old (.object x.flags) (.normal (.prepare (text p.source) (.object x.flags)),h)

theorem selected (p : Program) (ok : RegExpCopy.native h x.old = true) :
    select p x h := by
  have read : (ops p x).strings.isRegExp h (.object x.old) = some (.normal true,h) :=
    RegExpCopy.identified ok x.scope
  have sourceSlot : (ops p x).original x.old = some p.source := by
    change (if x.old = x.old then some p.source else none) = _
    rw [ite_eq_left rfl]
  exact RegExpDispatch.override read sourceSlot (by intro eq;cases eq) _ .construct

def allocate (h : World) := h.allocate (RegExpConstructor.raw StringFlags.prototype)

def build (p : Program) (x : Site) (h : World) := do
  guard (RegExpCopy.native h x.old && Strings.allowed p.source)
  let t ← peek p x h
  let (i,u) := allocate t
  guard ((x.slots p i).isNone && observedFlag p x u)
  finish runtime (machine p x u) i p.source p.flagText

def Ordered (p : Program) (x : Site) (h : World) (out : Objects.RegExpRecompile.Reply RegExpCell.Rule State) :=
  select p x h ∧ ∃ t, Observed p x h t ∧ x.slots p (allocate t).1 = none ∧
    Converted p x (allocate t).2 ∧ Finished runtime (machine p x (allocate t).2)
      (allocate t).1 p.source p.flagText out

def factory (p : Program) (x : Site) : RegExpConstructor.Ops State :=
  {ops p x with ctor := x.bound}

theorem instantiated (observed : Observed p x h t)
    (allowed : Strings.allowed p.source = true) (vacant : x.slots p (allocate t).1 = none)
    (seen : Converted p x (allocate t).2) (last : finish runtime (machine p x (allocate t).2)
      (allocate t).1 p.source p.flagText = some out) :
    RegExpInstantiate.instantiate (factory p x) runtime (machine p x h)
      (text p.source) (.object x.flags) = some out := by
  have a : RegExpConstructor.convert (factory p x) (allocate t).2 (text p.source) =
      some (.normal p.source,(allocate t).2) :=
    Strings.MatchCreation.primitive allowed (factory p x).strings _
  have b : RegExpConstructor.convert (factory p x) (allocate t).2 (.object x.flags) =
      some (.normal p.flagText,(allocate t).2) :=
    Strings.coerce_iff.mpr seen.2.2.2
  have free : guard ((x.slots p (allocate t).1).isNone = true) = some () := by
    rw [vacant];rfl
  refine Assign.bind_some_iff.mpr ⟨_,get_iff.mp observed.2.2.2,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,free,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,a,?_⟩
  exact Assign.bind_some_iff.mpr ⟨_,b,last⟩

theorem built (ok : build p x h = some out) :
    Ordered p x h out ∧ RegExpReflect.copy (ops p x) runtime (machine p x h) x.old
      (.object x.flags) x.bound = some out := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,hit,c⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,d,done⟩ := Assign.bind_some_iff.mp c
  obtain ⟨read,size⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded a)
  obtain ⟨empty,ready⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded d)
  change (x.slots p (allocate t).1).isNone = true at empty
  have vacant : x.slots p (allocate t).1 = none := by
    cases eq : x.slots p (allocate t).1 with
    | none => rfl
    | some => rw [eq] at empty;cases empty
  have get := observed hit
  have later := converted ready
  have first := selected p read
  exact ⟨⟨first,t,get,vacant,later,finished_iff.mp done⟩,
    Assign.bind_some_iff.mpr ⟨_,RegExpDispatch.run_iff.mpr first,
      instantiated get size vacant later done⟩⟩

end JsProof.Test262.RegExpNewTarget
