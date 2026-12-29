import Test262JSONTrap
import Test262JSONForwardLex
import Test262JSONStringRealm
import Test262JSONWrapper

/-! The only objects admitted as replacer elements are ordinary
objects with an own toString method. Keep the identity and result
of each such method. None has [[NumberData]] or [[StringData]].
The proxy's get trap raises on any key other than its allowed name. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONIgnoredKeys
open Objects
open Values (Text)
open GeneratorMeta (V Store key)
open JSONTrap (proxyId State Log)

inductive Item where
  | flag (b : Bool)
  | absent
  | empty
  | symbol
  | method (result : Text)
  deriving Repr, Lean.ToExpr

structure Roots where
  state : Store
  functions : List (ObjectId × Text) := []
  symbols : Nat := 0

def initial : Roots := ⟨JSONTrap.realm .length JSONTrap.blank,[],0⟩

def item (r : Roots) : Item → V × Roots
  | .flag b => (.primitive (.flag b),r)
  | .absent => (.undef,r)
  | .empty => (.primitive .null,r)
  | .symbol => (.symbol r.symbols,{r with symbols := r.symbols+1})
  | .method text =>
    let i := r.state.nodes.length
    let o := (Reviver.fresh 0).put Conversion.toStringKey (.fresh (.object (i+1)))
    let state := ((r.state.allocate o).2.allocate (Reviver.fresh 0)).2
    (.object i,{r with state,functions := (i+1,text)::r.functions})

def values (r : Roots) : List Item → List (Option V) × Roots
  | [] => ([],r)
  | x::xs =>
    let (v,next) := item r x
    let (tail,last) := values next xs
    (some v::tail,last)

def build (items : List Item) : Option (ObjectId × Roots) := do
  let (xs,r) := values initial items
  let array ← Arrays.literal (some 1) xs
  let (i,h) := r.state.allocate array
  return (i,{r with state := h})

def record (s : State) (k : Text) : State :=
  {s with extra := {s.extra with returns := (proxyId,k)::s.extra.returns}}

def intercept (allowed : Text) (s : State) (fn owner target : ObjectId)
    (k : Key) (recv : V) : Outcome Log V :=
  if JSONTrap.exactCall fn owner target && decide (recv = .object proxyId) then
    match k with
    | .string name => if name = allowed then (.normal .undef,record s name)
                      else JSONLive.raised (record s name)
    | .symbol _ => JSONLive.raised s
  else (.typeError,s)

def hooks (allowed : Text) : Proxies.Hooks Log :=
  {JSONTrap.hooks .length with read := intercept allowed}

def getV (allowed : Text) (s : State) : V → Text → Option (Outcome Log V)
  | .object i,k => JSONTrap.get (hooks allowed) s i (.string k)
  | v,k => JSONWriteHeap.read s v k

def body (r : Roots) (i : ObjectId) :=
  (r.functions.find? fun e => decide (i = e.1)).map Prod.snd

def writer (r : Roots) (allowed : Text) : JSONWrite.Ops Log :=
  {JSONWriteHeap.world r.state with
    getV := getV allowed
    isArray := JSONTrap.brand .length r.state
    length := JSONTrap.length .length
    callable := fun i => (body r i).isSome || i == JSONTrap.trapFn
    call := fun s i _ _ => (body r i).map fun text => (.normal (.primitive (.text text)),s)
    keys := fun _ _ => none }

def api (r : Roots) (allowed : Text) : JSONSetup.Ops Log where
  writer := writer r allowed
  boxedKey s _ := some (.normal none,s)
  boxedSpace _ _ := none

theorem ignored (r : Roots) (allowed : Text) (s : State) (before : Roots) (x : Item) :
    JSONSetup.item (api r allowed) s (item before x).1 = some (.normal none,s) := by
  cases x <;> rfl

theorem omitted (r : Roots) (allowed : Text) (s : State) (before : Roots) (text : Text)
    (other : JSONWrite.Ops Log) :
    JSONSetup.item {api r allowed with writer := other} s (item before (.method text)).1 =
      some (.normal none,s) := rfl

theorem miss {k allowed} (different : k ≠ allowed) (s : State) :
    intercept allowed s JSONTrap.trapFn JSONTrap.handlerId JSONTrap.targetId (.string k)
      (.object proxyId) = JSONLive.raised (record s k) := by
  change (if k = allowed then _ else _) = _
  rw [ite_eq_right different]

end JsProof.Test262.JSONIgnoredKeys
