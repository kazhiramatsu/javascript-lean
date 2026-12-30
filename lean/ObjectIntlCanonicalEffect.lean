import ObjectIntlCanonicalResult
import ObjectDefineProperty
import ObjectIntlOptions

/-!
Shared read and conversion projections for effectful locale requests.
The callbacks below are the only callable objects in each projection.
The list and error prototype are ordinary and fresh within the realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Effect
open Values (Text)
open Options (field ascii)
open Locales (text)
open Assign (indexKey lengthKey)

inductive Event where
  | length | has (k : Nat) | read (k : Nat)
  | convert (key : Key) | call (id : ObjectId) (receiver : Value) (args : List Value)
  | write (k : Nat) (v : Value)
  deriving Repr, DecidableEq

abbrev Log := List Event
abbrev Memory := Heap Log

def ordinary : Object := {prototype:=some 0}
def getKey := field "get"
def wrapper := ordinary.put getKey (.fresh (.object 6))
def getter : Descriptor := .accessor (some 6) none false false

def realm (target actor : Object) : Memory :=
  ⟨[{},ordinary,ordinary,target,actor,{}, {},wrapper,ordinary],[]⟩

def log (h : Memory) (e : Event) := {h with extra:=h.extra ++ [e]}
def reject : Calls Log := fun _ _ _ h => (.typeError,h)
def fail {A : Type} (h : Memory) : Outcome Log A :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 8}).2)

def failure : Calls Log := fun fn self args h =>
  if fn = 6 ∧ self = .object 3 ∧ args = [] then fail (log h (.call fn self args))
  else (.typeError,h)

def hooks : Properties.Hooks Log := ⟨reject,fun _ i => decide (i = 6)⟩

def accessor (h : Memory) (k : Key) :=
  Properties.defineProperty .object hooks h 3 (.object 3) k (.object 7)

def keyEvent (k : Key) : Option Event :=
  if k = lengthKey then some .length
  else if k = indexKey 0 then some (.read 0)
  else if k = indexKey 1 then some (.read 1)
  else none

def presence (k : Key) : Option Event :=
  if k = indexKey 0 then some (.has 0)
  else if k = indexKey 1 then some (.has 1)
  else none

def read (call : Calls Log) (h : Memory) (i : ObjectId) (k : Key) := do
  let e ← keyEvent k
  get call (log h e) i k (.object i) 2

def has (h : Memory) (i : ObjectId) (k : Key) : Option (Outcome Log Bool) := do
  let e ← presence k
  let hit ← search h i k 2
  return (.normal hit.isSome,log h e)

def indexed (call : Calls Log) : ArraySearch.Ops Log where
  get := read call
  has := has
  box := fun _ _ => none
  convert := fun _ _ => none

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩

def strings (conv : Conversion.Operations Log) : Strings.Ops Log :=
  ⟨codec,conv,11,fun _ _ => none⟩

def inert : Conversion.Operations Log :=
  ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩

def ops (call : Calls Log) (conv : Conversion.Operations Log) : Ops Log :=
  ⟨indexed call,strings conv,fun _ _ => none,1,2⟩

def pair (x : Value) : Object :=
  (ordinary.put (indexKey 0) (.fresh x)).put lengthKey (.fresh (ArrayCallback.indexValue 2))

def start (a : Object) (x : Value) := realm (pair x) a

theorem two {h t : Memory} {o : Ops Log} {i out}
    (length : o.indexed.get h i lengthKey = some (.normal (ArrayCallback.indexValue 2),t))
    (rest : Visited o i 2 0 [] t out) : Traversed o i h out := by
  have number : Strings.Coerced o.strings t (ArrayCallback.indexValue 2) .number
      o.strings.codec.asNumber (.normal (.ofNat 2),t) :=
    Strings.coerce_iff.mp (by rfl)
  refine .normal length (.normal number ?_)
  rw [ArraySearch.length_nat (n:=2) (by decide)]
  exact rest

theorem thrown {o : Ops Log} {h t : Memory} {i e}
    (outside : o.locale h i = none) (abrupt : Traversed o i h (.throwValue e,t)) (this : Value) :
    run o h this (.object i) = some (.throwValue e,t) := by
  have first : collectInput o h (.object i) = some (.throwValue e,t) := by
    rw [collectInput.eq_def]
    dsimp only
    have no : slot o h (.object i) = none := outside
    rw [no]
    exact scan_iff.mpr abrupt
  rw [run,first]
  rfl

end JsProof.Objects.Intl.Canonical.Effect
