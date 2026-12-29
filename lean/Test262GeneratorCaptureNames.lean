import Test262GeneratorEnter
import Test262AsyncNamedScopeCell

/-!
A named expression installs a fresh immutable non-strict cell.
Closures capture its environment identity, never the current value of
the Script variable. Getter and setter invocations use the latest
global property, and strictness belongs to the invoking reference.
The selector distinguishes captures before creation, during parameter
initialization and inside the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open GeneratorEnter (calls)

namespace Names
open AsyncNamedScope (Environment get assign named Effect)

inductive Origin where
  | before | parameter | body
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Expect where
  | literal (v : Datum)
  | self
  deriving Repr, Lean.ToExpr

inductive Action where
  | check (fromScope : Origin) (want : Expect)
  | setNull (fromScope : Origin) (catches : Bool)
  deriving Repr, Lean.ToExpr

structure Plan where
  generator : Bool
  withParameters : Bool
  identifier : String
  outside : Text
  actions : List Action
  deriving Repr, Lean.ToExpr

def global := 1

structure Capture where
  key : Key
  fn : ObjectId
  parameters : Bool
  body : Bool

abbrev World := Heap Capture
def outside (k : Key) (v : V) : Object :=
  {prototype:=some 0,properties:=[(k,.data v true true false)]}

def initial (k : Key) : World :=
  {nodes:=[{},outside k .undef],extra:=⟨k,2,false,false⟩}

def load (h : World) : Option V := do
  let (.normal v,_) ← Objects.get calls h global h.extra.key (.object global) 1 | none
  return v

def store (h : World) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set calls h global h.extra.key v (.object global) 1 | none
  return t

def create (h : World) (x : String) : World :=
  let fn := GeneratorMeta.fn 0 x 0
  let (i,t) := h.allocate fn
  {t with extra:={t.extra with fn:=i}}

/-- The global var exists as undefined when the expression occurs
before its initializer. No read of that value is captured early. -/
def construct (x : String) (v : V) (before : Bool) : Option World := do
  let h := initial (key x)
  if before then return create (← store h v) x
  store (create h x) v

def prepare (p : Plan) : Option World := do
  let h ← construct p.identifier (.primitive (.text p.outside)) p.withParameters
  return {h with extra:={h.extra with parameters:=p.withParameters}}

def runBody (h : World) : Option World :=
  some {h with extra:={h.extra with body:=true}}

def active (h : World) : Origin → Bool
  | .before => true
  | .parameter => h.extra.parameters
  | .body => h.extra.body

def scope (self outer : V) : Origin → Environment V
  | .before => [some ⟨outer,true,false⟩]
  | .parameter => named .direct self [some ⟨outer,true,false⟩]
  | .body => none :: named .direct self [some ⟨outer,true,false⟩]

def resolve (h : World) (site : Origin) : Option (Environment V) := do
  guard (active h site)
  let v ← load h
  return scope (.object h.extra.fn) v site

def probe (h : World) (site : Origin) : Option V :=
  (resolve h site).bind AsyncNamedScope.get

def set (strict : Bool) (h : World) (site : Origin) (rhs : V) : Option (Effect × World) := do
  let env ← resolve h site
  let (effect,next) ← assign strict rhs env
  match effect with
  | .changed => return (effect,← store h (← AsyncNamedScope.get next))
  | _ => return (effect,h)

theorem own (k : Key) (v : V) :
    (outside k v).own k = some (.data v true true false) :=
  Object.own_put ({prototype:=some 0} : Object) k _

theorem replace (k : Key) (old v : V) :
    (outside k old).put k (.data v true true false) = outside k v := by
  let a := (k,Descriptor.data v true true false)
  let b := (k,Descriptor.data old true true false)
  change Object.mk _ _ (if k = k then [a] else [b,a]) = outside k v
  rw [ite_eq_left rfl]
  rfl

theorem loaded {h : World} {v} (live : h.node global = some (outside h.extra.key v)) :
    load h = some v := by
  have read : Get calls h global h.extra.key (.object global) 1 (.normal v,h) :=
    ⟨_,.own live (own _ _),.data⟩
  rw [load,get_iff.mp read];rfl

theorem stored {h : World} {old} (live : h.node global = some (outside h.extra.key old)) (v) :
    store h v = some (h.setNode global (outside h.extra.key v)) := by
  have write : Objects.Set calls h global h.extra.key v (.object global) 1
      (.normal true,h.setNode global ((outside h.extra.key old).put h.extra.key
        (.data v true true false))) :=
    ⟨_,.own live (own _ _),.data (.replace live (own _ _))⟩
  rw [replace] at write
  rw [store,set_iff.mp write];rfl

def frame (x : String) (v : V) : World :=
  ⟨[{},outside (key x) v,GeneratorMeta.fn 0 x 0],⟨key x,2,false,false⟩⟩

theorem created (x : String) (v : V) (before : Bool) :
    construct x v before = some (frame x v) ∧ load (frame x v) = some v := by
  refine ⟨?_,loaded rfl⟩
  cases before with
  | false => exact stored (old:=.undef) rfl _
  | true =>
    have step := stored (h:=initial (key x)) (old:=.undef) rfl v
    rw [construct,ite_eq_left rfl,step]
    rfl

theorem immutable (strict : Bool) (self old rhs : V) :
    let frozen := AsyncNamedScope.expected strict
    assign strict rhs (scope self old .parameter) = some (frozen,scope self old .parameter) ∧
    assign strict rhs (scope self old .body) = some (frozen,scope self old .body) ∧
    AsyncNamedScope.get (scope self old .parameter) = some self ∧
    AsyncNamedScope.get (scope self old .body) = some self := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem different (strict : Bool) (self old rhs : V) :
    assign strict rhs (scope self old .before) = some (.changed,scope self rhs .before) ∧
      AsyncNamedScope.get (scope self rhs .before) = some rhs := ⟨rfl,rfl⟩

theorem remains {h : World} {v} (bound : load h = some v) (strict : Bool)
    {site : Origin} (inside : site ≠ .before) (live : active h site = true) (rhs : V) :
    set strict h site rhs = some (AsyncNamedScope.expected strict,h) ∧
    probe h site = some (.object h.extra.fn) := by
  have eq : resolve h site = some (scope (.object h.extra.fn) v site) := by
    rw [resolve,live]
    change (do let val ← load h
               return scope (.object h.extra.fn) val site) = _
    rw [bound];rfl
  rw [set,probe,eq]
  cases site with
  | before => contradiction
  | parameter | body => cases strict <;> exact ⟨rfl,rfl⟩

end Names
end JsProof.Test262.GeneratorCapture
