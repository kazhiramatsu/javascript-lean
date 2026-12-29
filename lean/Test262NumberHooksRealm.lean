import ObjectTagBound
import ObjectStringConversion
import Test262SymbolIdentity
import Test262NumericTextRules
import ObjectLineage

/-!
Ordinary numeric conversion in a projection with two literal receivers. Own valueOf and toString functions have distinct addresses and get the original receiver. ToNumber is represented as an actual but irrelevant own method. Test262Error is an allocated object, distinct from the native TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberHooks
open JsProof.Values JsProof.Objects

abbrev V := Objects.Value

inductive Body where
  | text (s : Text) | fresh | raise
  deriving Repr, DecidableEq, Lean.ToExpr

structure Methods where
  value : Option Body := none
  text : Option Body := none
  ignored : Option Nat := none
  stringFirst : Bool := false
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Site where
  | left | right
  deriving DecidableEq, Repr, Lean.ToExpr

def Site.id : Site → ObjectId | .left => 8 | .right => 12
def Site.value (s : Site) := s.id + 1
def Site.text (s : Site) := s.id + 2
def Site.other (s : Site) := s.id + 3

inductive Kind where
  | value | string | baseValue | baseString | ignored
  deriving Repr, DecidableEq

structure Event where
  site : Site
  kind : Kind
  deriving Repr, DecidableEq

abbrev Log := List Event
abbrev Memory := Heap Log
abbrev Reply := Outcome Log V
abbrev Result := Outcome Log Number

def key (s : String) := Key.string (Assignments.ascii s)
def empty : Object := {prototype:=some 0}
def root := (({} : Object).put Conversion.valueOfKey
  (.data (.object 1) true false true)).put Conversion.toStringKey
    (.data (.object 2) true false true)
def constructorKey := key "constructor"
def prototypeKey := key "prototype"
def errProto (id : ObjectId) := empty.put constructorKey (.data (.object id) true false true)
def errCtor (id : ObjectId) := empty.put prototypeKey (.data (.object id) false false false)
def harnessError := ({prototype:=some 3} : Object).put (key "message") (.fresh (.primitive (.text [])))
def nativeError : Object := {prototype:=some 5}

def put (o : Object) (k : Key) (i : ObjectId) (yes : Bool) :=
  if yes then o.put k (.fresh (.object i)) else o

def literal (s : Site) (m : Methods) :=
  let first := put empty (key "ToNumber") s.other m.ignored.isSome
  let value := fun obj => put obj Conversion.valueOfKey s.value m.value.isSome
  let text := fun obj => put obj Conversion.toStringKey s.text m.text.isSome
  if m.stringFirst then value (text first) else text (value first)

def initial (left right : Methods) : Memory :=
  ⟨[root,empty,empty,errProto 4,errCtor 3,errProto 6,errCtor 5,empty,
    literal .left left, empty,empty,empty,
    literal .right right,empty,empty,empty],[]⟩

def record (s : Site) (k : Kind) (h : Memory) :=
  {h with extra:=h.extra ++ [Event.mk s k]}

def Body.reply (h : Memory) : Body → Reply
  | .text units => (.normal (.primitive (.text units)),h)
  | .fresh =>
    let (id,t) := h.allocate empty
    (.normal (.object id),t)
  | .raise =>
    let (id,t) := h.allocate harnessError
    (.throwValue (.object id),t)

def inert : Calls Log := fun _ _ _ h => (.typeError,h)

def tags : Tagging.Operations Log where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get inert h i k v h.nodes.length

def dispatch (s : Site) (m : Methods) (h : Memory) (fn : V) : Option Reply :=
  if fn = .object s.value then m.value.map (Body.reply (record s .value h))
  else if fn = .object s.text then m.text.map (Body.reply (record s .string h))
  else if fn = .object s.other then
    m.ignored.map (fun n => (.normal (.primitive (.number (.ofNat n))),record s .ignored h))
  else if fn = .object 1 then some (.normal (.object s.id),record s .baseValue h)
  else if fn = .object 2 then Tagging.run tags (record s .baseString h) (.object s.id)
  else none

def conversion (s : Site) (m : Methods) : Conversion.Operations Log where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ fn := decide (fn = .object s.value ∨ fn = .object s.text ∨ fn = .object s.other ∨
    fn = .object 1 ∨ fn = .object 2)
  call h fn self args := if self = .object s.id ∧ args = [] then dispatch s m h fn else none

def ops (s : Site) (m : Methods) : Strings.Ops Log where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := conversion s m
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def attempt (s : Site) (m : Methods) (h : Memory) :=
  Strings.toNumber (ops s m) h (.object s.id)

def Coerced (s : Site) (m : Methods) (h : Memory) (out : Result) :=
  Strings.Coerced (ops s m) h (.object s.id) .number (ops s m).codec.asNumber out

theorem attempt_iff : attempt s m h = some out ↔ Coerced s m h out := Strings.coerce_iff

theorem Coerced.unique (p : Coerced s m h a) (q : Coerced s m h b) :
    a = b := Option.some.inj ((attempt_iff.mpr p).symm.trans (attempt_iff.mpr q))

theorem receiver (hit : (conversion s m).call h fn self args = some out) :
    self = .object s.id ∧ args = [] := by
  change (if self = .object s.id ∧ args = [] then dispatch s m h fn else none) = _ at hit
  split at hit
  · assumption
  · cases hit

theorem inherited (hit : (conversion s m).call h (.object 2) (.object s.id) [] = some out) :
    Tagging.Describes tags (record s .baseString h) (.object s.id) out := by
  apply Tagging.sound
  cases s <;> exact hit

theorem fresh_result (h : Memory) :
    ∃ i t, Body.reply h .fresh = (.normal (.object i),t) ∧ h.node i = none ∧
      t.node i = some empty ∧ (∀ j o, h.node j = some o → t.node j = some o) :=
  ⟨_,_,rfl,h.allocate_fresh empty,h.node_allocate empty,fun _ _ ok => Heap.allocate_preserves ok empty⟩

theorem raised (h : Memory) :
    ∃ i t, Body.reply h .raise = (.throwValue (.object i),t) ∧ h.node i = none ∧
      t.node i = some harnessError ∧ (∀ j o, h.node j = some o → t.node j = some o) :=
  ⟨_,_,rfl,h.allocate_fresh harnessError,h.node_allocate harnessError,fun _ _ ok => Heap.allocate_preserves ok harnessError⟩

end JsProof.Test262.NumberHooks
