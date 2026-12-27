import Test262EnumerateTrapsSyntax

/-!
A first live proxy guards the handler itself. Its get callback either
checks membership before reading an ordinary data property or records the
requested key and returns undefined. GetMethod re-runs this for each lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
inductive Event where
  | lookup (k : Key) (result : Option ObjectId)
  | listed (keys : List Key)
  | descriptor (k : Key) (d : Option Descriptor)
  | get (k : Key) (value : V)
  deriving Repr, Lean.ToExpr

abbrev Effects := List Event
abbrev HeapState := Heap Effects

-- Reserved distinct identities in each freshly initialized realm.
def prototype : ObjectId := 0
def base : ObjectId := 1
def handler : ObjectId := 2
def checker : ObjectId := 3
def inner : ObjectId := 4
def outer : ObjectId := 5
def checkFn : ObjectId := 6
def readFn : ObjectId := 7
def ownFn : ObjectId := 8
def keysFn : ObjectId := 9

def prop (o : Object) (name : String) (fn : ObjectId) :=
  o.put (key name) (.fresh (.object fn))

def methods : Object :=
  prop (prop (prop {} "getOwnPropertyDescriptor" ownFn) "get" readFn) "ownKeys" keysFn

def realm (active : Bool) (obj : Object) : HeapState :=
  ⟨[Arrays.build none 0 [],obj,if active then methods else {},prop {} "get" checkFn,
    {},{},{},{},{},{}],[]⟩

def beginRun (p : Program) : Option HeapState := do
  let (.object i,h) ← p.inputs.eval Test262.Enumerate.initial | none
  guard (i == base)
  guard (h.nodes.length == 2)
  return realm p.active (← h.node i)

def record (h : HeapState) (e : Event) : HeapState := {h with extra := e::h.extra}

def denied {A : Type} (h : HeapState) : Outcome Effects A := (.throwValue .undef,h)

def noCall : Calls Effects := fun _ _ _ => denied

def arrayFactory : Arrays.Factory Effects := ⟨some prototype,fun _ s => s⟩

def nameOf : Proxies.Method → Option Key
  | .keys => some (key "ownKeys")
  | .own => some (key "getOwnPropertyDescriptor")
  | .read => some (key "get")
  | _ => none

def checkLookup (h : HeapState) (obj : ObjectId) (m : Proxies.Method) :
    Outcome Effects (Option ObjectId) :=
  match m with
  | .read =>
    match (h.node obj).bind (fun o => o.own (key "get")) with
    | some (.data (.object fn) ..) => (.normal (some fn),h)
    | _ => denied h
  | _ => denied h

def inspect (active : Bool) (h : HeapState) (fn self target : ObjectId) (k : Key)
    (receiver : V) : Outcome Effects V :=
  if fn == checkFn && self == checker && target == handler && decide (receiver = .object inner)
  then
    if active then
      match (h.node target).bind (fun o => o.own k) with
      | some (.data (.object f) ..) => (.normal (.object f),record h (.lookup k (some f)))
      | _ => denied h
    else (.normal .undef,record h (.lookup k none))
  else denied h

def innerHooks (active : Bool) : Proxies.Hooks Effects :=
  {Proxies.inert with
    link := fun _ id => if id = inner then .live handler checker else .ordinary
    lookup := checkLookup
    read := inspect active}

def select (active : Bool) (h : HeapState) (obj : ObjectId) (m : Proxies.Method) :
    Outcome Effects (Option ObjectId) :=
  match nameOf m with
  | none => denied h
  | some k =>
    match Proxies.get (innerHooks active) noCall h obj k (.object obj) with
    | some (.normal (.object f),t) => (.normal (some f),t)
    | some (.normal (.primitive .undef),t) => (.normal none,t)
    | some (.throwValue e,t) => (.throwValue e,t)
    | some (.typeError,t) => (.typeError,t)
    | _ => denied h
end JsProof.Test262.EnumerateTraps
