import Test262TypedArrayDetachSyntax

/-! ECMA-262 §§23.2.3.30, 23.2.4.1–2, 23.2.5.1.3. The receiver passes
the slot check. Even with an out-of-bounds witness, start and a supplied
end undergo conversion, in that order, before species construction.
The original byte offset survives the out-of-bounds public getter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDetach
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayInstances

def ctor (k : Element) := Objects.Value.object (address .constructor k)

def Original (l : Layout) : Prop :=
  let h := projection l.kind .prototype (.named "constructor")
  let key := TypedArrayProperties.propertyKey (.named "constructor")
  ∀ call : Calls Unit, Get call h (address .prototype l.kind) key target 1 (.normal (ctor l.kind),h)

def IdentitySpecies (l : Layout) : Prop :=
  let h := projection l.kind .constructor .species
  let key := TypedArrayProperties.propertyKey .species
  ∀ fallback : Calls Unit, Get (TypedArrayInstances.dispatch (l.store .detached) fallback)
    h (address .constructor l.kind) key (ctor l.kind) 2 (.normal (ctor l.kind),h)

theorem species (l : Layout) : Original l ∧ IdentitySpecies l ∧
    (Node.concrete l.kind).constructible = true := by
  refine ⟨?_,?_,rfl⟩
  · intro call
    refine ⟨_,.own (holder_node _ _ _) ?_,.data (w:=true) (e:=false) (c:=true)⟩
    rw [own_key];rfl
  · intro fallback
    have entry : shared .constructor .species = some (.accessor (some 5) none false true) := rfl
    have search := inherited (key:=.species) rfl entry l.kind
    let h := projection l.kind .constructor .species
    have call : TypedArrayInstances.dispatch (l.store .detached) fallback 5 (ctor l.kind) [] h =
        (.normal (ctor l.kind),h) := rfl
    exact ⟨_,search,call ▸ Read.getter⟩

inductive Action where
  | convert (object : ObjectId) (result : Nat)
  | select (ctor : ObjectId)
  | construct (buffer : ObjectId) (offset size : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def actions (l : Layout) (start stop : Nat) : List Action :=
  let len := ((l.record .detached).length).getD 0
  let first := min start len
  let last := min stop len
  [.convert firstId start,.convert secondId stop,.select (address .constructor l.kind),
   .construct bufferId (l.offset + first * l.kind.bytes) (last - first)]

theorem conversions (l : Layout) (start stop : Nat) :
    actions l start stop =
      [.convert firstId start,.convert secondId stop,.select (address .constructor l.kind),
       .construct bufferId l.offset 0] := by
  change ([.convert firstId start,.convert secondId stop,.select (address .constructor l.kind),
    .construct bufferId (l.offset + min start 0 * l.kind.bytes)
    (min stop 0 - min start 0)] : List Action) = _
  rw [Nat.min_zero,Nat.min_zero,Nat.zero_mul,Nat.add_zero]

-- Only nonnegative exact integers reach this step. Both supplied
-- arguments already are exact ToIndex results. The next check after
-- alignment and length conversion is IsDetachedBuffer.
def initializeRegion (l : Layout) (offset count : Nat) : Option ErrorName :=
  if offset % l.kind.bytes ≠ 0 then some .rangeError
  else if count > 9007199254740991 then some .rangeError
  else match (l.store .detached).load bufferId with
    | .detached => some .typeError
    | .live _ => none

theorem construction (l : Layout) (aligned : l.offset % l.kind.bytes = 0) :
    initializeRegion l l.offset 0 = some .typeError := by
  rw [initializeRegion,aligned];rfl

def Arguments.values : Arguments → List V
  | .empty => []
  | .zero => [number 0]
  | .bigZero => [.primitive (.big 0)]
  | .poison .callback => [.object callbackId]
  | .poison _ => [.object firstId]
  | .twice => [.object firstId,.object firstId]
  | .flagged .. => [.object firstId,.object secondId]

def Arguments.validComparator : Arguments → Bool
  | .empty | .poison .callback => true
  | _ => false

theorem comparator (l : Layout) (cap : Capacity) (a : Arguments) :
    comparatorOK (l.store cap) a.values = a.validComparator := by
  cases a <;> try rfl
  case poison trap => cases trap <;> rfl

structure SubarrayAttempt (l : Layout) (start stop : Nat) : Prop where
  slot : enter (l.store .detached) target (Arguments.flagged start stop).values .slot = none
  outside : (l.record .detached).outOfBounds = true
  order : actions l start stop =
    [.convert firstId start,.convert secondId stop,.select (address .constructor l.kind),
     .construct bufferId l.offset 0]
  ownCtor : Original l
  getter : IdentitySpecies l
  constructible : (Node.concrete l.kind).constructible = true
  raised : initializeRegion l l.offset 0 = some .typeError

theorem subarray (l : Layout) (aligned : l.offset % l.kind.bytes = 0) (a b : Nat) :
    SubarrayAttempt l a b := by
  obtain ⟨ordinary,same,ok⟩ := species l
  exact ⟨rfl,rfl,conversions _ _ _,ordinary,same,ok,construction _ aligned⟩

end JsProof.Test262.TypedArrayDetach
