import Test262KeyedGroupCallback

/-!
Capture next once when obtaining the iterator. Use ordinary Get and
Call for every method, done, value and return. Object.groupBy alone
invokes the exotic-or-ordinary conversion protocol with a string hint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)

def get (x : Exercise) (h : Memory) (i : ObjectId) (k : Key) :=
  Objects.get (call x) h i k (.object i) h.nodes.length

def invoke (x : Exercise) (h : Memory) (method self : V) : Response :=
  match method with
  | .object i => if callable h i then call x i self [] h else (.typeError,h)
  | _ => (.typeError,h)

def capture (x : Exercise) (it : V) (h : Memory) : Option (Outcome Registers ObjectId) := do
  let .object i := it | return (.typeError,h)
  let out ← get x h i Keyed.Constructor.nextKey
  out.bind fun next t => some (.normal i,{t with extra := {t.extra with next := some next}})

def lookup (x : Exercise) (items : V) (h : Memory) : Option Response :=
  match items with
  | .object i => get x h i KeyedConstructor.iteratorKey
  | .primitive (.text _) =>
    Objects.get (call x) h ObjectBox.Brand.string.prototype KeyedConstructor.iteratorKey
      items h.nodes.length
  | _ => none

def acquire (x : Exercise) (items : V) (h : Memory) : Option (Outcome Registers ObjectId) := do
  let out ← lookup x items h
  out.bind fun method t => (invoke x t method items).bind (capture x)

def stepValue (x : Exercise) (result : V) (h : Memory) :
    Option (Outcome Registers (Option V)) := do
  let .object i := result | return (.typeError,h)
  let out ← get x h i Keyed.Constructor.doneKey
  out.bind fun done t => do
    if Objects.Properties.truthy done then return (.normal none,t)
    let value ← get x t i Keyed.Constructor.valueKey
    return value.map some

def next (x : Exercise) (it : ObjectId) (h : Memory) : Option (Outcome Registers (Option V)) := do
  let method ← h.extra.next
  (invoke x h method (.object it)).bind (stepValue x)

def conversion (x : Exercise) : Conversion.Operations Registers where
  get := get x
  callable h method := match method with
    | .object i => callable h i
    | _ => false
  call h method self vs := match method with
    | .object i => some (call x i self vs h)
    | _ => none

def toKey (v : V) (h : Memory) : Option (Outcome Registers Key) := do
  if let .symbol i := v then return (.normal (.symbol i),h)
  return (.normal (.string (← ObjectBox.text v)),h)

def convert (x : Exercise) (v : V) (h : Memory) : Option (Outcome Registers Key) := do
  let out ← Conversion.Exotic.run (conversion x) Symbols.Constant.toPrimitive.id h (some .string) v
  out.bind toKey

def methods (x : Exercise) : Keyed.Groups.Methods Registers :=
  ⟨hooks x,acquire x,next x,convert x⟩

variable {x : Exercise} {h t : Memory} {it i : ObjectId} {method v e : V}

theorem captured (ok : capture x (.object it) h = some (.normal i,t)) :
    i = it ∧ ∃ next u, Get (call x) h it Keyed.Constructor.nextKey (.object it)
      h.nodes.length (.normal next,u) ∧ t = {u with extra := {u.extra with next := some next}} := by
  obtain ⟨⟨r,_⟩,seen,rest⟩ := unpack ok
  cases r <;> cases rest
  exact ⟨rfl,_,_,get_iff.mpr seen,rfl⟩

theorem next_throw (stored : h.extra.next = some method)
    (failure : invoke x h method (.object it) = (.throwValue e,t)) :
    next x it h = some (.throwValue e,t) := by
  apply repack stored
  rw [failure];rfl

theorem converted {out : Outcome Registers Key} (ok : convert x v h = some out) :
    ∃ result, Conversion.Exotic.Converts (conversion x) Symbols.Constant.toPrimitive.id h
      (some .string) v result ∧ result.bind toKey = some out := by
  obtain ⟨_,step,finish⟩ := unpack ok
  exact ⟨_,Conversion.Exotic.run_iff.mp step,finish⟩

theorem conversion_throw
    (err : Conversion.Exotic.Converts (conversion x) Symbols.Constant.toPrimitive.id h
      (some .string) v (.throwValue e,t)) :
    convert x v h = some (.throwValue e,t) :=
  repack (Conversion.Exotic.run_iff.mpr err) rfl
end JsProof.Test262.KeyedGroup
