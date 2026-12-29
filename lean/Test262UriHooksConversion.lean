import Test262UriLiteralCall
import Test262BoxedRealm
import ObjectArrayWrite
import ObjectTagBound

/-!
ECMA-262 2025 §§7.1.1, 7.1.17, 19.2.6. Conversion uses the string hint, real inherited tags, typed exception completions and a fresh allocation per invoked object-valued callback. Function bodies are closed over their return or throw literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHooks
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open GeneratorMeta (V)

inductive Body where
  | text (s : Text)
  | object
  | fail (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Methods where
  value : Option Body
  string : Option Body
  deriving Repr, DecidableEq, Lean.ToExpr


/- The same heap projection as ArrayPrimitive.initial, specialized to
these closed text-valued callbacks. Keeping object identities stable
also preserves the pre/post allocation observation. The array evaluator
and the parseFloat/parseInt clients are not needed. -/
inductive Call where
  | inheritedNumber | inheritedString | number | string
  deriving Repr, DecidableEq

abbrev EventLog := List Call
abbrev Memory := Heap EventLog
abbrev Answer := Outcome EventLog V

def objectId := 3
def inheritedNumber := 4
def inheritedString := 5
def valueFn := 6
def stringFn := 7

def empty : Object := {prototype:=some 0}
def root := (({} : Object).put Conversion.valueOfKey
  (.data (.object inheritedNumber) true false true)).put Conversion.toStringKey
    (.data (.object inheritedString) true false true)

def install (o : Object) (slot : Option Body) (k : Key) (fn : ObjectId) : Object :=
  if slot.isSome then o.put k (.fresh (.object fn)) else o

def Methods.literal (m : Methods) : Object :=
  install (install empty m.value Conversion.valueOfKey valueFn)
    m.string Conversion.toStringKey stringFn

def initial (m : Methods) : Memory :=
  ⟨[root,Arrays.build (some 0) 0 [],Arrays.build (some 1) 0 [],
    m.literal,empty,empty,empty,empty,empty],[]⟩

def record (c : Call) (h : Memory) : Memory := {h with extra:=h.extra ++ [c]}

def Body.reply (h : Memory) : Body → Answer
  | .text s => (.normal (.primitive (.text s)),h)
  | .object =>
    let (i,t) := h.allocate empty
    (.normal (.object i),t)
  | .fail s => (.throwValue (.primitive (.text s)),h)

def inert : Calls EventLog :=
  fun _ _ _ h => (.throwValue (.primitive (.text (Assignments.ascii "unexpected callback"))),h)

def tags : Tagging.Operations EventLog where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ i => decide (i = 2 ∨ i = 1),fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get inert h i k v h.nodes.length

def dispatch (m : Methods) (h : Memory) (fn : V) : Option Answer :=
  if fn = .object valueFn then m.value.map (Body.reply (record .number h))
  else if fn = .object stringFn then m.string.map (Body.reply (record .string h))
  else if fn = .object inheritedNumber then some (.normal (.object objectId),record .inheritedNumber h)
  else if fn = .object inheritedString then Tagging.run tags (record .inheritedString h) (.object objectId)
  else none

def conversion (m : Methods) : Conversion.Operations EventLog where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object valueFn ∨ v = .object stringFn ∨
    v = .object inheritedNumber ∨ v = .object inheritedString)
  call h fn self args := if self = .object objectId ∧ args = [] then dispatch m h fn else none

-- No number, bigint or RegExp participates in a string-only conversion.
def operations (m : Methods) : Strings.Ops EventLog where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  conversion := conversion m
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

theorem receiver (hit : (conversion m).call h fn self args = some out) :
    self = .object objectId ∧ args = [] := by
  change (if self = .object objectId ∧ args = [] then dispatch m h fn else none) = _ at hit
  split at hit
  · assumption
  · cases hit

theorem fresh (h : Memory) :
    ∃ i t, Body.reply h .object = (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some empty ∧
      (∀ j o, h.node j = some o → t.node j = some o) :=
  ⟨_,_,rfl,h.allocate_fresh empty,h.node_allocate empty,
   fun _ _ hit => Heap.allocate_preserves hit _⟩

theorem inherited (hit : (conversion m).call h (.object inheritedString)
      (.object objectId) [] = some out) :
    Tagging.Describes tags (record .inheritedString h) (.object objectId) out :=
  Tagging.sound hit

def order (m : Methods) : EventLog :=
  match m.string with
  | some .object => [.string,if m.value.isSome then .number else .inheritedNumber]
  | some _ => [.string]
  | none => [.inheritedString]

def allocated (m : Methods) : Nat :=
  match m.string with
  | some .object => if m.value = some .object then 2 else 1
  | _ => 0

def trace (m : Methods) :=
  (Conversion.Exotic.run (conversion m) Symbols.Constant.toPrimitive.id (initial m)
    (some .string) (.object objectId)).map fun o => (o.2.extra,o.2.nodes.length)

theorem exact_trace (m : Methods) :
    trace m = some (order m,(initial m).nodes.length + allocated m) := by
  obtain ⟨v,s⟩ := m
  cases v with
  | none =>
    cases s with
    | none => rfl
    | some b => cases b <;> rfl
  | some a =>
    cases s with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

def Converts (m : Methods) :=
  Strings.Coerced (operations m) (initial m) (.object objectId) .string
    (operations m).codec.asText

theorem Converts.effects {out : Outcome EventLog Text} (ok : Converts m out) :
    out.2.extra = order m ∧ out.2.nodes.length = (initial m).nodes.length + allocated m := by
  have found := exact_trace m
  unfold trace at found
  cases ok with
  | typeError run | thrown run | value run _ =>
    rw [show Conversion.Exotic.run (conversion m) Symbols.Constant.toPrimitive.id (initial m)
        (some .string) (.object objectId) = some _ from Conversion.Exotic.run_iff.mpr run] at found
    exact Prod.mk.inj (Option.some.inj found)

theorem throws_first (v : Option Body) (e : Text) :
    let m : Methods := ⟨v,some (.fail e)⟩
    Strings.toText (operations m) (initial m) (.object objectId) =
      some (.throwValue (.primitive (.text e)),record .string (initial m)) := by
  cases v <;> rfl

end JsProof.Test262.UriHooks
