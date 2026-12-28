import Test262TemporalSubclassRealm
import ObjectLineage

/-!
The calls made by temporalHelpers.js, in source order. 'receiver'
passes a non-callable value directly to apply. 'returning' uses a
function returning that value instead. The final species getter case
only checks the prototype, with no resultAssertions call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)

inductive Sample where
  | missing | null | truth | text | symbol | number | big | plain
  deriving Repr, DecidableEq

def primitives : List Sample := [.truth,.text,.symbol,.number,.big]
def allValues : List Sample := [.missing,.null] ++ primitives ++ [.plain]

def Sample.value (id : ObjectId) (sym : SymbolId) : Sample → V
  | .missing => .undef
  | .null => .primitive .null
  | .truth => .primitive (.flag true)
  | .text => .primitive (.text (ascii "test"))
  | .symbol => .symbol (sym+1)
  | .number => .primitive (.number (.ofNat 7))
  | .big => .primitive (.big 7)
  | .plain => .object id

inductive Trial where
  | receiver (x : Sample)
  | returning (x : Sample)
  | staticSubclass
  | own (x : Sample)
  | missing
  | poison
  | subclass
  | factory (x : Sample)
  | invalid (x : Sample)
  | nullSpecies
  | missingSpecies
  | poisonSpecies
  deriving Repr, DecidableEq

def staticTrials :=
  allValues.map Trial.receiver ++ allValues.map Trial.returning ++ [.staticSubclass]

def instanceTrials :=
  (.null :: primitives).map Trial.own ++ [.missing,.poison,.subclass] ++
  allValues.map Trial.factory ++ (primitives ++ [Sample.plain]).map Trial.invalid ++
    [.nullSpecies,.missingSpecies,.poisonSpecies]

def Trial.static : Trial → Bool
  | .receiver _ | .returning _ | .staticSubclass => true
  | _ => false

def Trial.derived : Trial → Bool
  | .missing | .subclass | .nullSpecies | .missingSpecies => true
  | _ => false

def Trial.count (c : Trial) : Nat := if c.derived then 1 else 0

def Trial.observes : Trial → Bool
  | .poisonSpecies => false
  | _ => true

def trials (p : Request) := if p.init.isSome then instanceTrials else staticTrials

theorem shape : staticTrials.length = 17 ∧ instanceTrials.length = 26 ∧
    (staticTrials.filter Trial.observes).length = 17 ∧
    (instanceTrials.filter Trial.observes).length = 25 ∧
    staticTrials.Nodup ∧ instanceTrials.Nodup := by decide

theorem kind {c p} (mem : c ∈ trials p) : c.static = !p.init.isSome := by
  unfold trials at mem
  split at mem
  · next yes =>
    have h : ∀ t ∈ instanceTrials, Trial.static t = false := by decide
    rw [h _ mem,yes]
    rfl
  · next no =>
    have h : ∀ t ∈ staticTrials, Trial.static t = true := by decide
    rw [h _ mem,Bool.eq_false_iff.mpr no]
    rfl

def Trial.species (c : Trial) (id fn : ObjectId) (sym : SymbolId) : Object :=
  let desc : Descriptor :=
    match c with
    | .factory _ => .fresh (.object fn)
    | .invalid x => .fresh (x.value id sym)
    | .nullSpecies => .fresh (.primitive .null)
    | .missingSpecies => .fresh .undef
    | .poisonSpecies => .accessor (some fn) none true true
    | _ => .fresh .undef
  {properties := [(.symbol sym,desc)]}

def Trial.descriptor (c : Trial) (id fn box : ObjectId) (sym : SymbolId) : Descriptor :=
  match c with
  | .own x => .fresh (x.value id sym)
  | .poison => .accessor (some fn) none false false
  | .missing => .data .undef true false true
  | .subclass => .data (.object fn) true false true
  | .nullSpecies | .missingSpecies => .data (.object box) true false true
  | _ => .fresh (.object box)

def Trial.direct (c : Trial) (id fn : ObjectId) (sym : SymbolId) : V :=
  match c with
  | .receiver x => x.value id sym
  | _ => .object fn

def decoration (i : ObjectId) (d : Descriptor) : Object :=
  (Object.mk (some i) true []).put (key "constructor") d

def Trial.parent (c : Trial) (r : Realm) (d : Descriptor) : Object :=
  if c.derived then decoration r.parent d else {}

def Trial.self (c : Trial) (r : Realm) (i : ObjectId) (d : Descriptor) : Object :=
  if c.derived then {prototype := some i} else decoration r.parent d

end JsProof.Test262.TemporalSubclass
