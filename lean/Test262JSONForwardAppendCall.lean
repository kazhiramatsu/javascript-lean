import Test262JSONForwardWrite

/-! Each callback logs a template containing the current key,
the live JSON.stringify result and the source read by destructuring.
The effect is a single push into a nested array or a field update
on a nested object, followed by a fresh this[key] read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardAppend
open Objects
open Values (Text)
open GeneratorMeta (V Store ascii)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONForwardWrite (read push store)

structure Layout where
  head : Text
  middle : Text
  after : Text
  last : Text
  deriving Repr, Lean.ToExpr

structure Query where
  source : Text
  layout : Layout
  number : Nat
  target : Key
  field : Option Key
  payload : Text
  expected : List Text
  deriving Repr, Lean.ToExpr

abbrev State := Heap (List Text)
abbrev Program := List Query

def Layout.line (p : Layout) (key json : Text) (origin : Option Text) : Text :=
  p.head ++ key ++ p.middle ++ json ++ p.after ++ origin.getD (ascii "undefined") ++ p.last

def fires (p : Query) : V → Bool
  | .primitive (.number n) => n.strictEqual (.ofNat p.number)
  | _ => false

def modify (p : Query) (i : ObjectId) (v : V) (s : State) : Option State := do
  if !fires p v then return s
  let .object j ← read s i p.target | none
  let value := Objects.Value.primitive (.text p.payload)
  match p.field with
  | none => push s j value
  | some k => store s j k value

def Modified (p : Query) (i : ObjectId) (v : V) (s t : State) :=
  if fires p v then
    ∃ j, Get JSONReviver.noGetters s i p.target (.object i) s.nodes.length (.normal (.object j),s) ∧
      match p.field with
      | none => JSONForwardWrite.Pushed s j (.primitive (.text p.payload)) t
      | some k => store s j k (.primitive (.text p.payload)) = some t
  else s = t

theorem modified {p i v s t} (ok : modify p i v s = some t) : Modified p i v s t := by
  unfold modify Modified at *
  cases yes : fires p v with
  | false => rw [yes] at ok; cases ok; rfl
  | true =>
    rw [yes] at ok
    obtain ⟨recipient,got,ok⟩ := bind_some_iff.mp ok
    cases recipient with
    | primitive | symbol => cases ok
    | object j =>
      refine ⟨j,JSONForwardWrite.read_get got,?_⟩
      cases key : p.field with
      | none => rw [key] at ok; exact JSONForwardWrite.pushed ok
      | some k => rw [key] at ok; exact ok

def append (s : State) (line : Text) : State := { s with extra := s.extra ++ [line] }

def call (p : Query) (source : Store) (s : State) (i : ObjectId) (key : Text)
    (v : V) (context : Option Reviver.Context) : Option (Outcome (List Text) V) := do
  let some ctx := context | none
  guard (decide (s.node 0 = some {}))
  let (.normal (some text),t) ← JSONWrite.start (JSONWriteHeap.world source) 64 {} 0 s v | none
  let line := p.layout.line key text ctx.source
  guard (decide (line.length ≤ 9007199254740991) && decide (t.extra.length < 4294967295))
  let u ← modify p i v (append t line)
  let result ← read u i (.string key)
  return (.normal result,u)

def world (p : Query) (source : Store) : Reviver.Ops (List Text) :=
  { JSONReviver.ordinary source JSONReviver.noGetters (fun _ _ _ _ => none) with
    call := call p source }

def Observations (p : Query) (source : Store) :=
  ∀ {s i key v context out}, (world p source).call s i key v context = some out →
    ∃ ctx text t line u result,
      context = some ctx ∧ JSONForwardWrite.Observed s ctx ∧
      JSONWrite.Starts (JSONWriteHeap.world source) 64 {} 0 s v (.normal (some text),t) ∧
      line = p.layout.line key text ctx.source ∧
      line.length ≤ 9007199254740991 ∧ t.extra.length < 4294967295 ∧
      Modified p i v (append t line) u ∧
      Get JSONReviver.noGetters u i (.string key) (.object i) u.nodes.length (.normal result,u) ∧
      out = (.normal result,u)

theorem observations (p : Query) (source : Store) : Observations p source := by
  intro s i key v context out ok
  change call p source s i key v context = _ at ok
  cases context with
  | none => cases ok
  | some ctx =>
    unfold call at ok
    obtain ⟨_,initial,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨answer,t⟩,printed,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | throwValue | typeError => cases ok
    | normal text =>
      cases text with
      | none => cases ok
      | some text =>
        obtain ⟨_,bound,ok⟩ := bind_some_iff.mp ok
        obtain ⟨u,changed,ok⟩ := bind_some_iff.mp ok
        obtain ⟨result,readBack,ok⟩ := bind_some_iff.mp ok
        cases ok
        obtain ⟨size,space⟩ := Bool.and_eq_true_iff.mp (acceptedGuard bound)
        exact ⟨ctx,text,t,_,u,result,rfl,
          JSONForwardWrite.observed _ (of_decide_eq_true (acceptedGuard initial)) _,
          JSONWrite.start_iff.mp printed,rfl,of_decide_eq_true size,of_decide_eq_true space,
          modified changed,JSONForwardWrite.read_get readBack,rfl⟩

end JsProof.Test262.JSONForwardAppend
