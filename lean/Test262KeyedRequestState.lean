import Test262KeyedRequestRead

/-!
A receiver's table, symbol registry, callback closures and lexical
bindings live in one evolving store. Captured variables are resolved at
invocation time. Errors carry an allocated identity and explicit tag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

structure Event where
  id : ObjectId
  self : V
  args : List V
  deriving Repr, Lean.ToExpr

structure State where
  data : KeyedTable.State := KeyedInsert.initial
  handlers : List (ObjectId × Body) := []
  history : List Event := []
  raised : Option ObjectId := none

abbrev Response := Reply × State

def handler (s : State) (i : ObjectId) :=
  (s.handlers.find? fun p => decide (p.1 = i)).map Prod.snd

def allocate (s : State) (body : Body) : V × State :=
  let n := match body with | .capture _ => 1 | _ => 0
  let (i,h) := s.data.heap.allocate (ObjectBox.functionObject n)
  (.object i,{s with data := {s.data with heap := h},handlers := (i,body)::s.handlers})

def leaf (s : State) (v : Leaf) : Option (V × State) := do
  let (w,t) ← KeyedTable.value s.data v
  return (w,{s with data := t})

def argument (s : State) : Argument → Option (V × State)
  | .value e => leaf s e
  | .inlineFn body => some (allocate s body)

def update (s : State) (x : String) (v : V) : Option State := do
  guard (KeyedTable.writable s.data .update x)
  return {s with data := KeyedTable.assign s.data .update x v}

def declare (s : State) (b : KeyedTable.Binding) (x : String) (v : V) : Option State := do
  match b with
  | .update => update s x v
  | _ =>
    guard (ObjectBox.lookup s.data.heap x).isNone
    return {s with data := KeyedTable.assign s.data b x v}

def raise (s : State) : Response :=
  let (i,h) := s.data.heap.allocate KeyedTable.object
  (.throwValue (.object i),{s with data := {s.data with heap := h},raised := some i})

def finish (s : State) : End → Response
  | .emit d => (.normal (.primitive d),s)
  | .raises => raise s

def write (w : Write) := KeyedTable.Call.mk .set none [w.k,w.v]

def mutate (s : State) (w : Write) : Option Response := do
  let i ← KeyedTable.bound s.data w.owner
  let (r,t) ← KeyedTable.call s.data i (write w)
  return (r,{s with data := t})

def changed (s : State) (w : Write) (e : End) : Option Response := do
  let (r,t) ← mutate s w
  match r with
  | .normal _ => return finish t e
  | .typeError => return (.typeError,t)
  | .throwValue v => return (.throwValue v,t)

def countThrow (s : State) (x : String) (delta : Number) : Option Response := do
  let .primitive (.number n) ← ObjectBox.lookup s.data.heap x | none
  let result ← Compound.ArithmeticNumber.sum n delta
  return raise (← update s x (.primitive (.number result)))

def probe (s : State) (self : V) (args : List V) (a count : Datum) (value : Leaf) :
    Option Response := do
  guard (decide (self = .primitive a))
  guard (decide (num args.length = Value.primitive count))
  let (v,t) ← leaf s value
  guard (decide (ClassDefault.argument args = v))
  return (.normal .undef,t)

def body (s : State) (self : V) (args : List V) : Body → Option Response
  | .plain none e => some (finish s e)
  | .plain (some w) e => changed s w e
  | .probe a n value => probe s self args a n value
  | .countThrow x delta => countThrow s x delta
  | .capture x => do return (.normal .undef,← update s x (ClassDefault.argument args))

def callable (s : State) : V → Bool
  | .object i => (handler s i).isSome
  | _ => false

def called (s : State) (i : ObjectId) (self : V) (args : List V) :=
  {s with history := ⟨i,self,args⟩::s.history}

def call (s : State) (fn self : V) (args : List V) : Option Response := do
  let .object i := fn | none
  let b ← handler s i
  body (called s i self args) self args b

def save (s : State) (i : ObjectId) (b : Brand) (xs : Keyed.Table) :=
  {s with data := s.data.save i b xs}

def methods : Keyed.Insert.Methods State where
  table s := KeyedInsert.table s.data
  save := save
  reg s := s.data.reg
  callable := callable
  call := call

theorem saves : Keyed.Insert.Saves methods := by
  intro s i b xs
  change KeyedInsert.table (s.data.save i b xs) i = _
  rw [KeyedInsert.table,KeyedTable.saved];rfl

theorem fresh_error (s : State) :
    ∃ i, s.data.heap.node i = none ∧ (raise s).1 = .throwValue (.object i) ∧
      (raise s).2.raised = some i :=
  ⟨_,Heap.allocate_fresh s.data.heap KeyedTable.object,rfl,rfl⟩

theorem handler_here (s : State) (b : Body) :
    handler (allocate s b).2 s.data.heap.nodes.length = some b := by
  change (((s.data.heap.nodes.length,b)::s.handlers).find? (fun p =>
    decide (p.1 = s.data.heap.nodes.length))).map Prod.snd = some b
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true rfl];rfl
end JsProof.Test262.KeyedRequest
