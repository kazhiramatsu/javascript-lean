import Test262HTMLDDAIterator
import Test262YieldDelegateRules

/-! One self-iterable object with an optional fallback method. Every
call is dispatched by identity and receives the original object.
The common Generator and IteratorClose semantics determine whether to
forward a value or call with no arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADelegate
open Objects
open GeneratorMeta (V key)
open HTMLDDAGetMethod (World initial tag root slot)
open HTMLDDAIterator (iteratorKey)
open Assignment.Closing (Hooks)

inductive Form where
  | leave | counter | flag
  deriving Repr, Lean.ToExpr

inductive Branch where
  | loop | delegate (form : Form)
  deriving Repr, Lean.ToExpr

structure Program where
  branch : Branch
  typeError : Bool
  expectedUpdate : Bool
  deriving Repr, Lean.ToExpr

def iter : ObjectId := 3
def methodId : ObjectId := 4
def nextId : ObjectId := 5
def returnId : ObjectId := 6
def self : V := .object iter
def blank : V := .primitive (.text [])

def getKey : YieldDelegate.Field → Key
  | .iterator => iteratorKey
  | .next => key "next"
  | .leave => key "return"
  | .raise => key "throw"
  | .done => key "done"
  | .value => key "value"

def extra : Form → List (Key × Descriptor)
  | .leave => [(key "return",.fresh tag)]
  | .counter | .flag => [(key "throw",.fresh tag),(key "return",.fresh (.object returnId))]

def literal (f : Form) : Object := {prototype := some root,properties :=
  [(iteratorKey,.fresh (.object methodId)),(key "next",.fresh (.object nextId))] ++ extra f}

def home (f : Form) : World :=
  {initial with nodes := initial.nodes ++ [literal f,{},{}] ++
    match f with
    | .leave => []
    | .counter | .flag => [{}]}

def answer (finished : Option Bool) : Object := {prototype := some root,properties :=
  match finished with
  | none => []
  | some b => [(key "done",.fresh (.primitive (.flag b)))]}

def current : Form → Option Bool
  | .leave => none
  | .counter | .flag => some false

def alloc (h : World) (d : Option Bool) : Outcome HTMLDDAGetMethod.Trace V :=
  let (j,u) := h.allocate (answer d)
  (.normal (.object j),u)

def dispatch (f : Form) : Calls HTMLDDAGetMethod.Trace := fun fn receiver args h =>
  if fn = slot then HTMLDDAIterator.call fn receiver args h
  else if fn = methodId then (.normal receiver,h)
  else if fn = nextId then alloc h (current f)
  else if fn = returnId then alloc h (match f with
    | .counter => some true
    | .flag => some false
    | .leave => none)
  else (.typeError,h)

def hooks (f : Form) : Hooks HTMLDDAGetMethod.Trace := ⟨dispatch f, fun _ i =>
  [slot,methodId,nextId].contains i ||
    match f with
    | .leave => false
    | .counter | .flag => decide (i = returnId)⟩

def number (f : Form) := (home f).nodes.length
def advanced (f : Form) := ((home f).allocate (answer (current f))).2

theorem first_result (f : Form) :
    (home f).node (number f) = none ∧
    (advanced f).node (number f) = some (answer (current f)) :=
  ⟨(home f).allocate_fresh (answer (current f)),(home f).node_allocate _⟩

def fromCall (site : YieldDelegate.Site) :
    Outcome HTMLDDAGetMethod.Trace V → YieldDelegate.Response × World
  | (.normal v,t) => (.ok v,t)
  | (.typeError,t) => (.error (.typeError site),t)
  | (.throwValue e,t) => (.error (.user e),t)

def host (f : Form) : YieldDelegate.Host World := fun h query => do
  match query with
  | .get i k =>
    let (.normal v,t) ← Objects.get (dispatch f) h i (getKey k) (.object i) h.nodes.length | none
    return (.ok v,t)
  | .call site i fn args =>
    return fromCall site (Keyed.Constructor.call (hooks f) h i args fn)

theorem branded (f : Form) (h : World) (args : List V) (ok : HTMLDDAGetMethod.Supported args) :
    Keyed.Constructor.call (hooks f) h iter args tag =
      (.normal (.primitive .null),HTMLDDAGetMethod.logEvent h (.call self args)) :=
  HTMLDDAIterator.applied h self args ok

end JsProof.Test262.HTMLDDADelegate
