import Test262IteratorFlatDelegateState

/-! Iterator, generator, and helper next methods have separate
identities. The callback creates a suspended generator on each call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFlatDelegate
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response stuck)
open IteratorStream (identityFn)
open IteratorCrossBrand (genFn nextFn)
open IteratorMapped (Base)
open Assignment.Closing (Hooks)

def mapValue (h : Memory) : V → List V → Option Response
  | .primitive .undef,[.primitive (.number x),.primitive (.number _)] => do
    let (i,t) ← IteratorCrossBrand.generate h
    return (.normal (.object i),store t i (.entry x))
  | _,_ => none

theorem suspended {h x index out}
    (ok : mapValue h (.primitive .undef) [.primitive (.number x),.primitive (.number index)] = some out) :
    ∃ i t, IteratorCrossBrand.Generated h i t ∧ out = (.normal (.object i),store t i (.entry x)) ∧
      status out.2 i = some (.entry x) := by
  rw [mapValue] at ok
  obtain ⟨⟨i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨i,t,IteratorCrossBrand.generated made,rfl,remembers t i (.entry x)⟩

def invoke (b : Base) (offsets : List Nat) (h : Memory)
    (fn : ObjectId) (self : V) (args : List V) : Option Response := do
  if fn == genFn then return ← mapValue h self args
  if fn == identityFn then
    guard args.isEmpty
    return (.normal self,h)
  if fn == nextFn then
    let .object i := self | none
    guard args.isEmpty
    return ← next offsets h i
  IteratorMapped.sourceCall b h fn self args

def hooks (b : Base) (offsets : List Nat) : Hooks Cell :=
  ⟨fun fn self args h => (invoke b offsets h fn self args).getD (stuck h),
   fun h fn => fn == genFn || fn == nextFn || IteratorInputs.hooks.callable h fn⟩

def context (b : Base) (offsets : List Nat) :=
  {IteratorInputs.context with hooks := hooks b offsets}

theorem holds_inner (b offsets h x) :
    (hooks b offsets).call identityFn (.object x) [] h = (.normal (.object x),h) := rfl

theorem generator_next (b offsets h i) :
    (hooks b offsets).call nextFn (.object i) [] h =
      (next offsets h i).getD (stuck h) := by
  change (do return ← next offsets h i : Option Response).getD _ = _
  cases next offsets h i <;> rfl

theorem outer_next (b offsets h) (array : b.limit = none) :
    (hooks b offsets).call IteratorStream.arrayNext (.object b.source) [] h =
      (IteratorMapped.advance b.source h).getD (stuck h) := by
  change (IteratorMapped.sourceCall b h IteratorStream.arrayNext (.object b.source) []).getD _ = _
  unfold IteratorMapped.sourceCall
  rw [array,decide_eq_true (show Objects.Value.object b.source = .object b.source ∧
    ([] : List V) = [] from ⟨rfl,rfl⟩)]
  rfl

end JsProof.Test262.IteratorFlatDelegate
