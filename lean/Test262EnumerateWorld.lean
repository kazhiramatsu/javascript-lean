import Test262EnumerateSyntax

/-!
The realm records lexical values, fresh and registry symbol identities,
array branding, ordinary callback bodies and observations. No Script
inspects the global object or an intrinsic prototype. References that
would consult a missing binding are unsupported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | request (api : API) (argument : V) (before after : Option (List Key))
      (result : Objects.Completion ObjectId) (operations : List Objects.Enumerate.Event)
  | same (actual expected : V)
  | compare (actual expected : List V)
  deriving Repr, Lean.ToExpr

structure Context where
  locals : List (String × V) := []
  counter : Option (String × Nat) := none
  nextSymbol : Nat := 0
  registry : List (Text × SymbolId) := []
  arrays : List ObjectId := []
  getters : List (ObjectId × Getter) := []
  opaqueIds : List ObjectId := []
  events : List Event := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap Context
def initial : World := ⟨[Arrays.build none 0 []],{}⟩

def brand (i : ObjectId) (s : Context) : Context := {s with arrays := i::s.arrays}

def factory : Arrays.Factory Context := ⟨some 0,brand⟩

def box : Assign.Boxing Context :=
  Assign.freshBox (fun _ => none) (fun s _ _ => s)

def emit (h : World) (e : Event) : World :=
  {h with extra := {h.extra with events := e :: h.extra.events}}

def lookup (h : World) (x : String) : Option V := do
  if let some (y,count) := h.extra.counter then
    if x == y then return num count
  (h.extra.locals.find? fun p => p.1 == x).map Prod.snd

def update (h : World) (x : String) (fresh : Bool) (v : V) : Option World := do
  guard ((lookup h x).isNone == fresh)
  guard (!h.extra.counter.any fun p => p.1 == x)
  return {h with extra := {h.extra with locals := (x,v) :: h.extra.locals}}

def initCounter (h : World) (x : String) : Option World := do
  guard (h.extra.counter.isNone && (lookup h x).isNone)
  return {h with extra := {h.extra with counter := some (x,0)}}

def increment (h : World) (x : String) : Option World := do
  let some (y,n) := h.extra.counter | none
  guard (x == y && n < 9007199254740991)
  return {h with extra := {h.extra with counter := some (y,n+1)}}

def visible (h : World) (i : ObjectId) : Bool := !h.extra.opaqueIds.contains i

def resolve (h : World) (x : String) : Option ObjectId := do
  let .object i ← lookup h x | none
  guard (visible h i)
  return i

def existing (h : World) (label : Text) :=
  (h.extra.registry.find? fun p => decide (p.1 = label)).map Prod.snd

def intern (h : World) (label : Text) : SymbolId × World :=
  match existing h label with
  | some i => (i,h)
  | none =>
    let id := h.extra.nextSymbol
    (id,{h with extra := {h.extra with nextSymbol := id+1,registry := (label,id)::h.extra.registry}})

def Atom.eval (h : World) : Atom → Option V
  | .literal v => some v
  | .localName x => lookup h x
  | .registry label => (existing h label).map .symbol

def Label.eval (h : World) : Label → Option (Key × World)
  | .plain k => some (k,h)
  | .registry label =>
    let (i,t) := intern h label
    some (.symbol i,t)
  | .indirect x => do
    match ← lookup h x with
    | .symbol i => return (.symbol i,h)
    | .primitive (.text units) => return (.string units,h)
    | _ => none

def newFunction (h : World) (body : Option Getter) : ObjectId × World :=
  let (id,t) := h.allocate {}
  let fs := match body with | none => t.extra.getters | some g => (id,g)::t.extra.getters
  (id,{t with extra := {t.extra with getters := fs,opaqueIds := id::t.extra.opaqueIds}})

def arrow (h : World) (name : String) : Option World := do
  let fn := (({} : Object).put (key "length") (.data (num 0) false false true)).put
    (key "name") (.data (str name) false false true)
  let (id,t) := h.allocate fn
  update t name true (.object id)

def tag (h : World) (name array : String) : Option World := do
  let i ← resolve h array
  guard (h.extra.arrays.contains i)
  update h name true (str "[object Array]")
end JsProof.Test262.Enumerate
