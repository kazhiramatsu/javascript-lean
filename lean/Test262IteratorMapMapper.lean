import Test262IteratorMapRealm

/-!
OrdinaryCallBindThis precedes each callback. The two arguments stay
observable through the function's arguments object, even if there is
only one formal. Neither formals nor the arguments objects are
mutated. Record pushes use the shared array edit plan.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open ArrayCallback (bindThis BindsThis argumentRecord)

def noBoxes : Assign.Boxing State := fun _ _ => none

def bind (strict : Bool) (h : Memory) (self : V) :=
  bindThis noBoxes Id.global strict h self

def recorded (args : ObjectId) (self : V) :=
  (object.put (key "args") (.fresh (.object args))).put (key "thisArg") (.fresh self)

def log (h : Memory) (v : V) : Option (V × Memory) := do
  return (.undef,← Append.push h Id.log [v])

def scaled (h : Memory) (self x k : V) (factor : Number) : Option (V × Memory) := do
  let (i,t) := h.allocate (argumentRecord Id.root [x,k])
  let (j,u) := t.allocate (recorded i self)
  let z ← Append.push u Id.log [.object j]
  let .primitive (.number n) := x | none
  return (.primitive (.number (← Compound.ArithmeticNumber.product n factor)),z)

def execute (body : Body) (h : Memory) (self x k : V) : Option (V × Memory) :=
  match body with
  | .args =>
    let (i,t) := h.allocate (argumentRecord Id.root [x,k])
    log t (.object i)
  | .receiver _ => log h self
  | .values =>
    some (h.extra.value,{h with extra:={h.extra with value:=h.extra.later,later:=.primitive .null}})
  | .list _ factor _ => scaled h self x k factor
  | _ => none

def callback (strict : Bool) (body : Body) (h : Memory) (self : V)
    (args : List V) : Option (V × Memory) := do
  let (actual,t) ← bind strict h self
  let [x,k] := args | none
  execute body t actual x k

def bad (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with unsupported:=true}})

def invoke (strict : Bool) (body : Body) : Calls State := fun fn self args h =>
  if fn = Id.opener ∧ self = .object Id.source ∧ args = [] then openIterator h
  else if fn = Id.advance ∧ some self = h.extra.active.map Value.object ∧ args = [] then
    advance body h
  else if fn = Id.mapper then
    match callback strict body h self args with
    | some (v,t) => (.normal v,t)
    | none => bad h
  else bad h

def hooks (strict : Bool) (body : Body) : Hooks State where
  call := invoke strict body
  callable _ fn := decide (Id.opener ≤ fn ∧ fn ≤ Id.mapper)

def ops (strict : Bool) (body : Body) : ArrayFrom.Ops State where
  hooks := hooks strict body
  length := ArrayFrom.lengthOf (hooks strict body)
  construct := fun h _ size => ArrayFrom.arrayTarget Id.arrayProto h size
  define := ArrayFrom.arrayDefine
  finish := ArrayFrom.arrayLength

variable {mode : Bool} {b : Body} {h t : Memory} {self x k result : V}

theorem bound (ok : callback mode b h self [x,k] = some (result,t)) :
    ∃ actual u, BindsThis noBoxes Id.global h mode self actual u ∧
      execute b u actual x k = some (result,t) := by
  obtain ⟨⟨actual,u⟩,binding,ran⟩ := unpack ok
  exact ⟨actual,u,ArrayCallback.bindThis_iff.mp binding,ran⟩

theorem unbound (h : Memory) (mode : Bool) :
    bind mode h .undef = some ((if mode then .undef else .object Id.global),h) := by
  cases mode <;> rfl

theorem explicit_receiver (h : Memory) (mode : Bool) (i : ObjectId) :
    bind mode h (.object i) = some (.object i,h) := ArrayCallback.object_this

theorem two_arguments (x k : V) :
    let o := argumentRecord Id.root [x,k]
    o.own lengthKey = some (.data (ArrayFrom.index 2) true false true) ∧
    o.own (indexKey 0) = some (.fresh x) ∧
    o.own (indexKey 1) = some (.fresh k) ∧
    o.own (indexKey 2) = none := ⟨rfl,rfl,rfl,rfl⟩

theorem pushed (ok : log h x = some (result,t)) :
    result = .undef ∧ ∃ o n, h.node Id.log = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      Append.Executes h (ArrayEnds.insert Id.log n n [x]).script t := by
  obtain ⟨_,hit,rest⟩ := unpack ok
  cases rest
  obtain ⟨_,_,node,len,_,plan⟩ := Append.plan hit
  exact ⟨rfl,_,_,node,len,plan⟩

theorem numeric_result {n factor : Number}
    (ok : scaled h self (.primitive (.number n)) k factor = some (result,t)) :
    ∃ y, Compound.ArithmeticNumber.product n factor = some y ∧ result = .primitive (.number y) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨y,product,done⟩ := unpack rest
  cases done
  exact ⟨_,product,rfl⟩
end JsProof.Test262.IteratorMap
