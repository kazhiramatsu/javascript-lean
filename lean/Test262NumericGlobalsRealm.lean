import Test262NumericGlobalsAPI

/-!
Shared heap for global isFinite and isNaN coercion scripts. Identity 3 is obj or obj1, 4 is obj2, 5 is the Test262Error prototype. Symbol identity 0 is well-known. Symbol(1) creates a distinct identity. Only relevant descriptors are present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGlobals
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals
open JsProof.Objects.Conversion (valueOfKey toStringKey)

/-- Captured call events in reverse order. The ordinary prefix and getters
consume no argument. Exotic methods get exactly the ToNumber hint. -/
structure Event where
  fn : ObjectId
  receiver : V
  args : List V
  deriving Repr, DecidableEq, Lean.ToExpr

structure Local where
  called : Number := .posZero
  events : List Event := []
  active : Option (ObjectId × Datum) := none
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Store := Heap Local

def proto : Object := {properties := [
  (valueOfKey,.data (.object 1) true false true),
  (toStringKey,.data (.object 2) true false true)]}

def ordinary (items : List (Key × Descriptor) := []) : Object :=
  {prototype := some 0,properties := items}

def symbolKey : Key := .symbol 0

def realm (left : Object) (right : Object := {}) : Store :=
  ⟨[proto,{}, {},left,right,{}, {}, {}, {}, {}, {}, {}, {}],{}⟩

def freshError : Object :=
  {prototype := some 5,properties := [(.string [109,101,115,115,97,103,101],.fresh (.primitive (.text [])))]}

def singleton : Object := {properties := [
  (.string [48],.fresh (.primitive (.number (.ofNat 42)))),
  (.string [108,101,110,103,116,104],.data (.primitive (.number (.ofNat 1))) true false false)]}

def annotate (h : Store) (fn : ObjectId) (receiver : V) (args : List V) : Store :=
  {h with extra := {h.extra with events := ⟨fn,receiver,args⟩ :: h.extra.events}}

def raiseTest (h : Store) : Outcome Local V :=
  let (i,t) := h.allocate freshError
  (.throwValue (.object i),t)

theorem raised_fresh (h : Store) :
    raiseTest h = (.throwValue (.object h.nodes.length),(h.allocate freshError).2) ∧
    h.node h.nodes.length = none ∧ (h.allocate freshError).2.node h.nodes.length = some freshError :=
  ⟨rfl,h.allocate_fresh freshError,h.node_allocate freshError⟩

def getter : Calls Local := fun fn receiver args h =>
  let t := annotate h fn receiver args
  if fn = 10 then raiseTest t else (.typeError,t)

def methods (h : Store) (fn : V) : Bool :=
  match fn with
  | .object i => decide (i = 1 ∨ i = 2 ∨ (6 ≤ i ∧ i < 13)) ||
      h.extra.active.any (fun pair => pair.1 == i)
  | _ => false

/-- Only functions installed by this grammar are callable. 1 is inherited
Object.prototype.valueOf. The two poisoned ordinary methods set called to
NaN, so they are observable even if their own result has the right type.
Each user function with a captured return literal gets a fresh identity.
The old binding cannot escape the Script. -/
def body (i : ObjectId) (receiver : V) (h : Store) : Option (Outcome Local V) := do
  match i with
  | 1 => return (.normal receiver,h)
  | 6 | 7 | 10 => return raiseTest h
  | 8 | 9 => return (.normal (.primitive (.number .posInfinity)),
      {h with extra := {h.extra with called := .nan}})
  | 11 =>
    let (id,t) := h.allocate singleton
    return (.normal (.object id),t)
  | 12 => return (.normal (.symbol 0),h)
  | _ =>
    let (id,d) ← h.extra.active
    guard (id = i ∧ h.extra.called = .posZero)
    return (.normal (.primitive d),{h with extra := {h.extra with called := .ofNat 1}})

def conversion : Conversion.Operations Local where
  get h i key := get getter h i key (.object i) 2
  callable := methods
  call h fn receiver args := do
    let .object i := fn | none
    body i receiver (annotate h i receiver args)

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩

def ops : Strings.Ops Local := ⟨codec,conversion,0,fun _ _ => none⟩

theorem lookup_iff :
    conversion.get h i key = some out ↔ Get getter h i key (.object i) 2 out :=
  get_iff.symm

def assign (h : Store) (v : V) : Option Store := do
  let (.normal true,t) ← set getter h 3 symbolKey v (.object 3) 2 | none
  return t

theorem assigned :
    assign h v = some t ↔ Objects.Set getter h 3 symbolKey v (.object 3) 2 (.normal true,t) := by
  rw [set_iff]
  constructor
  · intro step
    obtain ⟨⟨c,u⟩,hit,next⟩ := Assign.bind_some_iff.mp step
    cases c with
    | normal b => cases b <;> cases next; exact hit
    | _ => cases next
  · intro ok
    rw [assign,ok]
    rfl

end JsProof.Test262.NumericGlobals
