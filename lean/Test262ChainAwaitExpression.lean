import Test262ChainAwaitHeap

/-!
Order of array construction, property access and application on the two sides of an Await. The identity function is available from function instantiation. Its argument is allocated strictly after the property reference is captured.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open AsyncEdge (Op World Driver Execution Transition)

inductive Site where
  | unit (s : Text) (i : Nat)
  | nil
  | head (nested : Bool) (x i : Nat)
  | key (nested : Bool) (x y index : Nat)
  | slot (first last index : Nat)
  | argument (x y index : Nat)
  deriving Lean.ToExpr

inductive Continue where
  | value
  | key (s : Saved)
  | slot (id : ObjectId) (index : Nat)
  | argument (s : Saved) (index : Nat)

abbrev Pause := Continue × V × Store

def lifted (h : Store) (base : V) (xs : List (Link V V)) : Option Pause := do
  let (.normal v,t) ← run ops h (.value base) xs | none
  pure (.value,v,t)

def fieldRef (h : Store) (name : String) (v : V) : Option (Saved × Store) := do
  let (i,u) := object h name v
  let (.normal p,w) ← step ops u (.value (.object i)) (.next true (.index (str name))) | none
  prepare ops w p false

def beginExpr (h : Store) : Site → Option Pause
  | .unit s i => lifted h (.primitive (.text s)) [.next true (.index (num i))]
  | .nil => lifted h (.primitive .null) [.next true (.index (str "a"))]
  | .head nested x i =>
    let (a,h) := array h [x]
    if nested then
      let (b,h) := object h "a" (.object a)
      lifted h (.object b) [.next true (.index (str "a")),.next false (.index (num i))]
    else lifted h (.object a) [.next true (.index (num i))]
  | .key nested x y i => do
    let (a,h) := array h [x,y]
    let (s,h) ← if nested then fieldRef h "c" (.object a)
                 else prepare ops h (.value (.object a)) true
    pure (.key s,num i,h)
  | .slot first last index =>
    let (a,h) := array h [first]
    some (.slot a index,num last,h)
  | .argument x y i => do
    let e ← h.extra.identity
    let (s,h) ← fieldRef h "d" (.object e)
    let (a,h) := array h [x,y]
    pure (.argument s i,.object a,h)

def finishExpr (h : Store) (k : Continue) (v : V) : Option (Datum × Store) := do
  let (.normal (.primitive d),t) ← (match k with
    | .value => some (.normal v,h)
    | .key s => chain (resume ops h s (.index v)) (fun p t => load ops t p)
    | .slot i index => do
      let t ← second h i v
      run ops t (.value (.object i)) [.next true (.index (num index))]
    | .argument s index =>
      chain (resume ops h s (.apply v)) (fun p t =>
        run ops t p [.next false (.index (num index))])) | none
  pure (d,t)

def appendCall (h : Store) (receiver v : V) : Store :=
  {h with extra := {h.extra with calls := (receiver,v)::h.extra.calls}}

/-- A paused property call cannot drop its receiver or reread its method.
The newly built argument is passed intact to the body of the hoisted
identity function before the final index reference is evaluated. -/
theorem called {h : Store} {saved : Saved} {base k receiver e}
    (prop : saved.ref = .property base k receiver) (loaded : saved.base = .object e)
    (named : h.extra.identity = some e) (arg : V) :
    resume ops h saved (.apply arg) =
      some (.normal (.value arg),appendCall h receiver arg) := by
  rw [resume,perform,prop,loaded]
  change chain (invoke h (.object e) receiver [arg]) _ = _
  rw [invoke]
  rw [permit named]
  rfl

inductive Index where
  | field
  | poison (message : Text)

def unvisited (nested : Bool) (reason : Text) : List (Link Index V) :=
  if nested then [.next true (.index .field),.next false (.index (.poison reason))]
  else [.next true (.index (.poison reason))]

def dead (h : Store) (nested : Bool) (reason : Text)
    (effect : Store → Text → Option (Outcome Memory V)) :=
  let alternate : Ops Memory Index V :=
    {ops with index := fun t i => match i with
      | .field => some (.normal (str "arr"),t)
      | .poison message => effect t message}
  run alternate h (.value .undef) (unvisited nested reason)

theorem dead_unchanged (h nested reason effect) :
    dead h nested reason effect = some (.normal .undef,h) := by
  cases nested <;> rfl

/-- The fresh object used as the receiver of Function.prototype.call has
a single data property whose value is the unique native input promise.
The promise's internal slots are in the queue model, not in this record. -/
def native := (initial false).allocate {prototype := some 0}

def fromThis (ref : V) :=
  let (i,h) := object native.2 "a" ref
  (run ops h (.value (.object i)) [.next true (.index (str "a"))],h)

theorem read_fromThis (ref : V) : (fromThis ref).1 = some (.normal ref,(fromThis ref).2) := by
  rfl

end JsProof.Test262.ChainAwait
