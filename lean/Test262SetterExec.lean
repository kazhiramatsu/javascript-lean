import Test262SetterRead

/-! A single heap threads through the observations and all operator
calls. A search-only Script can compare the opaque identities of the
intrinsic Number and eval functions. Only their identity, numeric
properties, prototype path and length are materialized. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SetterScripts
open Objects

def initial (search : Bool) : Realm :=
  let h := SearchEffects.initial
  if !search then h else
    let (number,t) := h.allocate (CallbackScripts.routine 1)
    let (evaluator,u) := t.allocate (CallbackScripts.routine 1)
    SearchEffects.bindName (SearchEffects.bindName u Intrinsic.number.name (.object number))
      Intrinsic.evaluator.name (.object evaluator)

theorem distinct_intrinsics :
    ∃ a b, a ≠ b ∧ SearchEffects.lookup (initial true) "Number" = some (.object a) ∧
      SearchEffects.lookup (initial true) "eval" = some (.object b) ∧
      (initial true).node a = some (CallbackScripts.routine 1) ∧
      (initial true).node b = some (CallbackScripts.routine 1) :=
  ⟨13,14,by decide,rfl,rfl,rfl,rfl⟩

def compare (v : V) (h : Realm) (negative : Bool) (expected : Scalar) : Option Realm := do
  let x ← expected.eval
  guard (ArrayScripts.same negative v (.primitive x))
  return h

def Expect.finish (h : Realm) (out : Objects.Completion V) : Expect → Option Realm
  | .throws kind => if SearchEffects.matchesError h kind out then some h else none
  | want => do
    let .normal v := out | none
    match want with
    | .check =>
      let .primitive (.flag true) := v | none
      return h
    | .same negative expected => compare v h negative expected
    | .bind fresh name =>
      guard (fresh || (SearchEffects.lookup h name).isSome)
      return SearchEffects.bindName h name v
    | .discard => return h
    | .throws _ => none

def executeCall (functions : CallbackScripts.Table) (m : Machine) (c : CallbackScripts.Call) :
    Option (Outcome State V) :=
  (c.request m.heap).bind fun (r,start) =>
    ArrayCallback.invoke (ops m.entries functions) start r SearchScripts.budget

def callResult (functions : CallbackScripts.Table) (m : Machine) (c : CallbackScripts.Call)
    (want : Expect) : Option Machine := do
  let (out,h) ← executeCall functions m c
  return {m with heap := ← want.finish h out}

def searchResult (m : Machine) (c : SearchEffects.Call) (neg : Bool) (v : Scalar) :
    Option Machine := do
  let (.normal x,h) ← c.eval m.heap | none
  return {m with heap := ← compare x h neg v}

def constructorResult (m : Machine) (key : Key) (neg : Bool) (v : Scalar) :
    Option Machine := do
  let (.normal x,h) ← get m.entries m.heap ArrayScripts.arrayCtor key | none
  return {m with heap := ← compare x h neg v}

def expose (h : Realm) (target : String) (k : Key) (b : Intrinsic) : Option Realm := do
  let .object receiver ← SearchEffects.lookup h target | none
  let v ← SearchEffects.lookup h b.name
  SearchEffects.write h receiver k v

def step (functions : CallbackScripts.Table) (m : Machine) : Statement → Option Machine
  | .ordinary s => do return {m with heap := ← CallbackScripts.step functions m.heap s}
  | .observe c want => callResult functions m c want
  | .define p => p.install m
  | .method p => do return {m with heap := ← p.install m.heap}
  | .expose target k b => do return {m with heap := ← expose m.heap target k b}
  | .readArray k neg v => constructorResult m k neg v
  | .search c neg v => searchResult m c neg v

def hoist (ss : List Statement) : Option (CallbackScripts.Table × Realm) :=
  CallbackScripts.instantiate [] (initial (ss.any Statement.lookup))
    (ss.filterMap Statement.declaration)

def execute (functions : CallbackScripts.Table) (m : Machine) : List Statement → Option Machine
  | [] => some m
  | s :: ss => (step functions m s).bind fun t => execute functions t ss

def run (ss : List Statement) : Option Machine :=
  (hoist ss).bind fun (functions,start) => execute functions ⟨start,[]⟩ ss

def check (ss : List Statement) := admitted ss && (run ss).isSome

end JsProof.Test262.SetterScripts
