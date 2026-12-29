import Test262GeneratorPause
import Test262GeneratorMethodState
import Test262BoxedRealm
import Test262SymbolIdentity
import Test262GeneratorMetaRealm
import ObjectBoxing

/-!
The two operands of in are a string key and an ordinary object.
The Boolean prototype is updated through ordinary Set. Delegation
gets the method on a temporary wrapper with the primitive receiver.
The generator's own this binding depends on the strict flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def noCall : Calls BoxedBrand.State := fun _ _ _ h => (.typeError,h)
def boolProto := BoxedBrand.Family.boolean.proto
def valueOf := BoxedBrand.Method.booleanValue.id
def iterFn := 21
def nextFn := 22
def shared := 23
def innerProto := 24
def outerProto := 25

def base : World :=
  let sharedNode : Object := {prototype:=some 0,properties:=[(key "next",BoxedBrand.link nextFn)]}
  let g : Object := {prototype:=some 0,properties:=[(key "prototype",.data (.object innerProto) true false false)]}
  {BoxedBrand.initial with nodes:=List.append BoxedBrand.nodes [g,{},sharedNode,
    {prototype:=some shared},{prototype:=some shared}]}

def read (h : World) (i : Nat) (field : Key) (receiver : V) : Option V := do
  let (.normal v,_) ← Objects.get noCall h i field receiver h.nodes.length | none
  return v

def get (h : World) (i : Nat) (field : Key) := read h i field (.object i)

def set (h : World) (i : Nat) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set noCall h i k v (.object i) h.nodes.length | none
  return t

def install (h : World) : Option World := do
  let .object ctor ← get h 1 (key "Boolean") | none
  let .object proto ← get h ctor (key "prototype") | none
  set h proto iteratorKey (.object iterFn)

def boxing : Boxing.Realm BoxedBrand.State where
  objectPrototype := 0
  wrapperPrototype v := match v with
    | .primitive (.flag _) => some boolProto
    | _ => none
  remember s i v := match v with
    | .primitive d => {s with slots:=(i,d)::s.slots}
    | _ => s

def toObject (h : World) (v : V) : Option (Nat × World) := do
  let ⟨.normal i,t,_⟩ ← Boxing.run boxing h .valueOf v | none
  return (i,t)

def bindThis (strict : Bool) (h : World) (v : V) : Option (V × World) := do
  if strict then return (v,h)
  let (i,t) ← toObject h v
  return (.object i,t)

def receiver (strict : Bool) (h : World) (b : Bool) :=
  if strict then flag b else Objects.Value.object h.nodes.length

theorem binding (strict : Bool) (h : World) (b : Bool) :
    ∃ t, bindThis strict h (flag b) = some (receiver strict h b,t) ∧
      BoxedBrand.ThisValue .boolean t.extra.slots (receiver strict h b) (.flag b) := by
  cases strict with
  | true => exact ⟨_,rfl,.direct rfl⟩
  | false =>
    refine ⟨_,rfl,.boxed ?_ rfl⟩
    change BoxedBrand.slot ((h.nodes.length,Datum.flag b)::h.extra.slots) h.nodes.length = _
    rw [BoxedBrand.slot,List.find?_cons]
    dsimp only
    have same : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
    rw [same]
    rfl

theorem unboxed (strict : Bool) (h : World) (b : Bool) :
    ∃ x t, bindThis strict h (flag b) = some (x,t) ∧
      BoxedBrand.invoke .booleanValue t.extra.slots x [] = .normal (flag b) := by
  obtain ⟨t,ok,valid⟩ := binding strict h b
  exact ⟨_,_,ok,BoxedBrand.branded (m:=.booleanValue) valid []⟩

def unbox (h : World) (v : V) : Option (V × World) := do
  let (i,t) ← toObject h v
  guard (read t i (key "valueOf") v = some (.object valueOf))
  let .normal x := BoxedBrand.invoke .booleanValue t.extra.slots v [] | none
  return (x,t)

def object (inherited : Bool) (h : World) : Option (Nat × World) := do
  if inherited then
    let (i,t) := h.allocate (({prototype:=some 0} : Object).put (key "hit") (.fresh (flag true)))
    let (j,u) := t.allocate {prototype:=some i}
    return (j,← install u)
  let (i,t) := h.allocate {}
  return (i,← set t i (key "hit") (flag true))

def has (h : World) (i : Nat) (k : Text) : Option Bool := do
  return (← search h i (.string k) h.nodes.length).isSome

theorem membership (inherited : Bool) :
    ∃ i h, object inherited base = some (i,h) ∧
      has h i (ascii "hit") = some true ∧ has h i (ascii "miss") = some false ∧
      (∃ target, Search h i (key "hit") h.nodes.length (some target) ∧
        (target.owner = i ↔ inherited = false)) ∧
      Search h i (key "miss") h.nodes.length none := by
  cases inherited with
  | false =>
    refine ⟨_,_,rfl,rfl,rfl,⟨⟨26,.fresh (flag true)⟩,search_iff.mpr rfl,?_⟩,search_iff.mpr rfl⟩
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | true =>
    refine ⟨_,_,rfl,rfl,rfl,⟨⟨26,.fresh (flag true)⟩,search_iff.mpr rfl,?_⟩,search_iff.mpr rfl⟩
    exact ⟨(fun h => by cases h),(fun h => by cases h)⟩

end JsProof.Test262.YieldRelation
