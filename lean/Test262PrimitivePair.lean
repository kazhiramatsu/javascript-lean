import Test262SymbolRegistry
import ObjectExoticPrimitive

/-! A closed pair of user conversion methods on an ordinary object.
The object owns both names. Neither @@toPrimitive nor other properties
can be supplied by its unmodified Object.prototype. Methods can append
text, return a primitive or a fresh object, or throw a fresh harness
error. The second Get uses the state left by the first attempt. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitivePair
open Objects Conversion
open Values (Datum Text)

inductive End where
  | value (v : Datum)
  | object
  | harness
  deriving Repr, Lean.ToExpr

structure Method where
  marker : Text
  result : End
  deriving Repr, Lean.ToExpr

structure Pair where
  toString : Option Method
  valueOf : Option Method
  deriving Repr, Lean.ToExpr

def Pair.atHint (p : Pair) : Hint → Option Method
  | .string => p.toString
  | .number => p.valueOf

def other : Hint → Hint
  | .number => .string
  | .string => .number

def fn : Hint → ObjectId
  | .string => 2
  | .number => 3

def supplied (p : Pair) (k : Hint) : Objects.Value :=
  if (p.atHint k).isSome then .object (fn k) else .primitive .null

def subject (p : Pair) : Object :=
  { prototype := some 0, properties :=
    [(toStringKey,.fresh (supplied p .string)),(valueOfKey,.fresh (supplied p .number))] }

structure Log where
  text : Text
  called : List Hint

abbrev World := Heap Log
abbrev Reply := Outcome Log Objects.Value
abbrev Attempt := Outcome Log (Option Objects.Value)

-- Only the inherited constructor is inspected by assert.throws.
def errorPrototype : Object :=
  {prototype := some 0,properties :=
    [(PrimitiveHome.key "constructor",.data (.object 5) true false true)]}

def harnessError : Object := {prototype := some 4}

def start (p : Pair) (prefixText : Text) : World :=
  ⟨[{},subject p,{},{},errorPrototype,{}],⟨prefixText,[]⟩⟩

def note (h : World) (k : Hint) (m : Method) : World :=
  {h with extra := ⟨h.extra.text ++ m.marker,k :: h.extra.called⟩}

def blank : Object := {prototype := some 0}

def invoke (h : World) (k : Hint) (m : Method) : Reply :=
  let t := note h k m
  match m.result with
  | .value v => (.normal (.primitive v),t)
  | .object =>
    let (i,u) := t.allocate blank
    (.normal (.object i),u)
  | .harness =>
    let (i,u) := t.allocate harnessError
    (.throwValue (.object i),u)

def resolve : Objects.Value → Option Hint
  | .object 2 => some .string
  | .object 3 => some .number
  | _ => none

def callable (p : Pair) (_ : World) (v : Objects.Value) : Bool :=
  ((resolve v).bind p.atHint).isSome

def call (p : Pair) (h : World) (f receiver : Objects.Value)
    (args : List Objects.Value) : Option Reply := do
  guard (receiver = .object 1 ∧ args = [])
  let k ← resolve f
  return invoke h k (← p.atHint k)

def read (h : World) (i : ObjectId) (key : Key) :=
  Objects.get (fun _ _ _ t => (.typeError,t)) h i key (.object i) 2

def ops (p : Pair) : Operations Log := ⟨read,callable p,call p⟩

def trial (p : Pair) (h : World) (k : Hint) : Attempt :=
  match p.atHint k with
  | none => (.normal none,h)
  | some m => (invoke h k m).map candidate

def run (p : Pair) (h : World) (k : Hint) : Reply :=
  let first := trial p h k
  match first.1 with
  | .normal none => finish (trial p first.2 (other k))
  | _ => finish first

structure Ready (p : Pair) (h : World) : Prop where
  root : h.node 0 = some {}
  receiver : h.node 1 = some (subject p)

theorem ready (p : Pair) (s : Text) : Ready p (start p s) := ⟨rfl,rfl⟩

theorem argument_free (ok : call p h f receiver args = some out) :
    receiver = .object 1 ∧ args = [] := by
  rw [call] at ok
  obtain ⟨_,bound,_⟩ := Assign.bind_some_iff.mp ok
  unfold guard at bound
  split at bound
  · assumption
  · cases bound

theorem frame (m : Method) (k : Hint) (node : h.node i = some o) :
    (invoke h k m).2.node i = some o := by
  cases m with
  | mk label e =>
    cases e with
    | value => exact node
    | object => exact Heap.allocate_preserves (h := note h k ⟨label,.object⟩) node blank
    | harness => exact Heap.allocate_preserves (h := note h k ⟨label,.harness⟩) node harnessError

theorem called (h : World) (k : Hint) (m : Method) :
    (invoke h k m).2.extra = ⟨h.extra.text ++ m.marker,k :: h.extra.called⟩ := by
  cases m with | mk label e => cases e <;> rfl

theorem first_frame (installed : Ready p h) (k : Hint) : Ready p (trial p h k).2 := by
  rw [trial]
  cases p.atHint k with
  | none => exact installed
  | some m => exact ⟨frame m k installed.root,frame m k installed.receiver⟩

end JsProof.Test262.PrimitivePair
