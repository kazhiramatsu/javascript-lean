import Test262ProxyCallArguments
import Test262HTMLDDAIterator
import ObjectIntegrityProxy
import ObjectArrayDescriptor
import ObjectDelete

/-! Reflect.defineProperty, ES2025 §§7.3, 10.1, 10.4.2, 10.5.6,
28.1.3 and B.3.6. Each independent reset of the target begins a
fresh projection of the realm. Preserve aliases within each segment.
No comparison result is an input to the abstract operations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V key num flag)
open Properties (Fields)

inductive Reply where
  | scalar (v : V)
  | descriptor (d : Fields)
  | dense (xs : List V)
  | typeError
  | rangeError
  | thrown (v : V)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Replies := List Reply

def status (b : Bool) : Reply := .scalar (flag b)

inductive Action where
  | data (entry symbolValue : V)
  | resize (xs : List V) (size : Nat)
  | write (assigned result requested : V)
  | attributes (config enumVal payload result : V)
  | primitives
  | extensions (own inherited attempted : V)
  | configure (first : V) (to : Bool)
  | enumerate (x y : V) (first second : Bool)
  | exchange (x y : V)
  | writable (v : V) (first second : Bool)
  | numeric (v left right : V)
  | functions (a b c d : ObjectId)
  | results (xs : List V) (requested : V)
  | claim (current answer changed missing same : V)
  | coercion (initial stringify extract : V)
  deriving Repr, Lean.ToExpr

structure Program where
  action : Action
  expected : Replies
  deriving Repr, Lean.ToExpr

-- Reserve distinct identities for host, target, handler, method,
-- proxy, caller descriptor, accessor functions and inherited storage.
def root : ObjectId := 0
def slot : ObjectId := 1
def target : ObjectId := 2
def handler : ObjectId := 3
def methodId : ObjectId := 4
def proxy : ObjectId := 5
def attrs : ObjectId := 6
def fnA : ObjectId := 7
def fnB : ObjectId := 8
def inherited : ObjectId := 9
def hostId : ObjectId := 10
def tagged : V := .object slot
def prop := key "prop"
def xKey := key "x"
def yKey := key "y"
def symKey := Key.symbol 64
def plain : Object := ProxyCall.dataObject
def negZero : V := .primitive (.number .negZero)
def nan : V := .primitive (.number .nan)

structure Notice where
  fn : ObjectId
  receiver : ObjectId
  target : ObjectId
  property : Key
  descriptor : ObjectId

abbrev Seen := List Notice
abbrev World := Heap Seen

def row (k : Key) (v : V) := plain.put k (.fresh v)
def realm (o : Object) (d parent : Object := plain) : World :=
  ⟨[{},plain,o,row (key "defineProperty") (.object methodId),plain,plain,d,plain,plain,
    parent,{extensible := false,properties := [(key "IsHTMLDDA",.data tagged false true false)]}],[]⟩

def noCall : Calls Seen := fun _ _ _ h => (.typeError,h)
def hooks : Properties.Hooks Seen := ⟨noCall,fun _ i => i == fnA || i == fnB⟩

def loadValue (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get noCall h i k (.object i) h.nodes.length | none
  return v

theorem published (o d parent : Object) :
    let h := realm o d parent
    Get noCall h hostId (key "IsHTMLDDA") (.object hostId) h.nodes.length (.normal tagged,h) :=
  get_iff.mpr rfl

theorem index_bound : slot ≠ target ∧ slot ≠ proxy ∧ attrs ≠ handler ∧ fnA ≠ fnB :=
  by decide

theorem truth :
    HTMLDDA.truth slot tagged = false ∧ HTMLDDA.truth slot (.object target) = true ∧
    HTMLDDA.nullish tagged = false := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.HTMLDDAReflect
