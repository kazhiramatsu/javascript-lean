import Test262ChainFlowAccess

/-!
Fresh data objects, a receiver-sensitive method, a nullary function returning a fresh object, ordinary assignment and a computed index that can itself use optional access. The event trace records attempted computed evaluation, updates and receiver identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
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

inductive Body where
  | member
  | emptyObject

inductive Event where
  | call (target : ObjectId) (receiver : V) (args : List V)
  | computed (name : String)
  | increment

structure State where
  locals : List (String × V) := []
  roles : List (ObjectId × Body) := []
  events : List Event := []

abbrev World := Heap State

def initial : World :=
  ⟨[{},GeneratorMeta.fn 0 "" 0,Objects.Arrays.build (some 0) 0 []],{}⟩

def record (h : World) (e : Event) : World :=
  {h with extra := {h.extra with events := e::h.extra.events}}

def fetch (h : World) (x : String) := ValueChoice.getLocal x h.extra.locals

def put (h : World) (x : String) (v : V) : World :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

theorem get_after_put (h : World) (x : String) (v : V) :
    fetch (put h x v) x = some v := by
  change ValueChoice.getLocal x ((x,v)::h.extra.locals) = _
  rw [ValueChoice.getLocal,ite_eq_left rfl]

def fresh (h : World) (fields : List (String × V)) :=
  h.allocate {prototype := some 0,properties := fields.map fun (n,v) => (key n,.fresh v)}

def role (i : ObjectId) : List (ObjectId × Body) → Option Body
  | [] => none
  | (j,b)::rest => if i = j then some b else role i rest

def mark (h : World) (i : ObjectId) (b : Body) : World :=
  {h with extra := {h.extra with roles := (i,b)::h.extra.roles}}

def receiverHeap (v : V) : World :=
  let (i,h) := initial.allocate (GeneratorMeta.fn 1 "b" 0)
  let (inner,h) := fresh (mark h i .member) [("c",v)]
  let (outer,h) := fresh h [("b",.object i),("_b",.object inner)]
  put h "a" (.object outer)

def nestedHeap (v : V) : World :=
  let (p,h) := initial.allocate {prototype := some 0,properties :=
    [GeneratorMeta.hidden "constructor" (.object (initial.nodes.length+1)) true]}
  let (fn,h) := h.allocate (GeneratorMeta.fn 1 "fn" 0 [GeneratorMeta.link p true])
  let (inner,h) := fresh (mark h fn .emptyObject) [("b",v)]
  let (outer,h) := fresh h [("a",.object inner)]
  put (put h "obj" (.object outer)) "fn" (.object fn)

def computedBase (k : Nat) : ObjectId × World :=
  let h := put initial "a" .undef
  let (b,h) := fresh h [("e",num k)]
  let (c,h) := fresh (put h "b" (.object b)) []
  (c,put h "c" (.object c))

def computedHeap (k n m : Nat) : Option World := do
  let (i,h) := computedBase k
  let t ← writeNew h i .undef (num n)
  let (d,u) := t.allocate (Objects.Arrays.build (some 2) 1 [some (num m)])
  pure (put u "d" (.object d))

theorem computed_assignment {k n m h} (ok : computedHeap k n m = some h) :
    ∃ t, ∀ calls, Objects.Set calls (computedBase k).2 (computedBase k).1
      (key "undefined") (num n) (.object (computedBase k).1)
      (computedBase k).2.nodes.length (.normal true,t) := by
  obtain ⟨t,write,_⟩ := unpack ok
  obtain ⟨_,converted,_,set⟩ := assigned write
  cases converted
  exact ⟨_,set⟩

def absentHeap := put (put initial "nul" (.primitive .null)) "undf" .undef
def skippedHeap (n : Nat) := put (put initial "a" .undef) "x" (num n)

def increment (h : World) : Option (Outcome State V) := do
  let .primitive (.number x) ← fetch h "x" | none
  let y ← Compound.ArithmeticNumber.sum x (.ofNat 1)
  let v := Objects.Value.primitive (.number y)
  pure (.normal v,record (put h "x" v) .increment)

def invoke (h : World) (callee receiver : V) (args : List V) : Option (Outcome State V) := do
  let .object i := callee | some (.typeError,h)
  let code ← role i h.extra.roles
  let t := record h (.call i receiver args)
  match code with
  | .member => data t receiver (str "_b") receiver
  | .emptyObject =>
    let (j,u) := fresh t []
    pure (.normal (.object j),u)

inductive Base where
  | name (x : String)
  | undef | null
  deriving Lean.ToExpr

def Base.value (h : World) : Base → Option V
  | .name x => fetch h x
  | .undef => some .undef
  | .null => some (.primitive .null)

inductive Index where
  | field (name : String)
  | nested (base : Base) (name : String)
  | increment
  deriving Lean.ToExpr

inductive Args where
  | empty | increment
  deriving Lean.ToExpr

abbrev Part := Link Index Args

def plain : Ops State V Unit where
  read := data
  index h raw := some (.normal raw,h)
  arguments h _ := some (.normal [],h)
  invoke := invoke

def index (h : World) : Index → Option (Outcome State V)
  | .field x => some (.normal (str x),h)
  | .increment => increment h
  | .nested base field => do
    let t := record h (.computed field)
    let v ← base.value t
    run plain t (.value v) [.next true (.index (str field))]

def args (h : World) : Args → Option (Outcome State (List V))
  | .empty => some (.normal [],h)
  | .increment => chain (increment h) fun v t => some (.normal [v],t)

def ops : Ops State Index Args := ⟨data,index,args,invoke⟩

end JsProof.Test262.ChainFlow
