import Test262SuppressionRealm

/-! Computed keys and ordinary conversion hooks for message arguments. The callback table retains each method identity, receiver, hint list and abrupt result. A string-producing hook can also update a captured lexical cell. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

inductive Behavior where
  | absent
  | answer (s : Values.Text)
  | symbol
  | failure
  | poison (s : Values.Text)
  | observe (s : Values.Text)
  deriving Repr, Lean.ToExpr

inductive Member where
  | primitive | string | value
  deriving Repr, DecidableEq, Lean.ToExpr

def Member.key : Member → Key
  | .primitive => .symbol primitiveSymbol
  | .string => Conversion.toStringKey
  | .value => Conversion.valueOfKey

def Member.args : Member → List V
  | .primitive => [Conversion.Exotic.argument (some .string)]
  | _ => []

inductive Message where
  | literal (v : V)
  | symbol
  | record (members : List (Member × Behavior))
  deriving Repr, Lean.ToExpr

def cell := key "messageStringified"
def setFlag (h : World) : Option World := do
  expect h 45 "messageStringified" (flag false)
  ResourceNewTarget.write .sync h 45 "messageStringified" (flag true)

/-- A freshly allocated slot reserves one new id above the fixed symbols.
No program can obtain the bookkeeping object. -/
def symbol (h : World) : Option (V × World) := do
  expect h 2 "Symbol" (.object 19)
  let (i,t) := h.allocate {}
  return (.symbol (i+64),t)

def respond (h : World) : Behavior → Option (Outcome Slots V)
  | .absent => none
  | .answer s => some (.normal (.primitive (.text s)),h)
  | .symbol => do
    let (v,t) ← symbol h
    return (.normal v,t)
  | .poison s => some (.throwValue (.primitive (.text s)),h)
  | .failure => do
    expect h 2 "Test262Error" (.object 34)
    expect h 34 "prototype" (.object 35)
    let p : Object := {prototype := some 35}
    let (i,t) := h.allocate (p.put (key "message") (.data (str "") true true true))
    return (.throwValue (.object i),t)
  | .observe s => do
    let t ← setFlag h
    return (.normal (.primitive (.text s)),t)

structure Entry where
  id : ObjectId
  member : Member
  behavior : Behavior

abbrev Table := List Entry

def method (table : Table) (receiver : ObjectId) : Invoke := fun h f thisArg args => do
  let .object i := f | none
  let some b := table.find? (fun e => e.id == i) | none
  guard (thisArg = .object receiver ∧ args = b.member.args)
  guard (callable h i)
  respond h b.behavior

def install (i : ObjectId) : List (Member × Behavior) → Table → World → Option (Table × World)
  | [],entries,h => some (entries,h)
  | (m,b)::ms,entries,h => do
    if m = .primitive then
      expect h 2 "Symbol" (.object 19)
      expect h 19 "toPrimitive" (.symbol primitiveSymbol)
    let (v,entries,t) := match b with
      | .absent => (Objects.Value.undef,entries,h)
      | _ =>
        let (id,t) := makeFunction false h
        (Objects.Value.object id,⟨id,m,b⟩ :: entries,t)
    let o ← t.node i
    guard (o.own m.key).isNone
    let t := t.setNode i (o.put m.key (.data v true true true))
    install i ms entries t

structure Prepared where
  value : V
  heap : World
  call : Invoke := fun _ _ _ _ => none

def prepare (h : World) : Message → Option Prepared
  | .literal v => do
    if v = .undef then expect h 2 "undefined" .undef
    return ⟨v,h,fun _ _ _ _ => none⟩
  | .symbol => do
    let (v,t) ← symbol h
    return ⟨v,t,fun _ _ _ _ => none⟩
  | .record ms => do
    let (i,u) := h.allocate plain
    let (entries,t) ← install i ms [] u
    return ⟨.object i,t,method entries i⟩

def issue (m : Prepared) (h : World) :=
  Suppressed.construct (ordinary h m.call) (some 38) {message := m.value} h

theorem issued {m h r} (ok : issue m h = some r) :
    Suppressed.Constructed (ordinary h m.call) (some 38) {message := m.value} h r :=
  Suppressed.construct_iff.mp ok

theorem observation {h s r} (ok : respond h (.observe s) = some r) :
    ∃ t, r = (.normal (.primitive (.text s)),t) ∧
    Reads .sync h 45 "messageStringified" (flag false) ∧
    Objects.Set (ResourceStack.calls .sync) h 45 cell (flag true) (.object 45) 1 (.normal true,t) := by
  obtain ⟨t,run,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨⟩,before,write⟩ := Assign.bind_some_iff.mp run
  cases last
  exact ⟨_,rfl,expected before,ResourceNewTarget.written write⟩

end JsProof.Test262.Suppression
