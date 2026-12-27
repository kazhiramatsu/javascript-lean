import Test262StringSearch

/-! A projected fresh realm for ordinary method calls. Every selected
String intrinsic has its own function identity. An assignment evaluates
the source property and uses the ordinary [[Set]] of the destination.
An inherited or borrowed method receives the original base value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCalls
open Objects
open StringScripts (World State getter)
open PrimitiveHome (key)

inductive Method where
  | position (m : Strings.Position)
  | search (m : Strings.Search)
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .position m => m.name
  | .search m => m.name

def Method.arity : Method → Nat
  | .position m => StringPosition.library.arity m
  | .search _ => 1

def Method.plan : Method → Objects.Value → List Objects.Value → Strings.Plan
  | .position m => m.plan
  | .search m => m.plan

def Method.resolve (name : String) : Option Method :=
  match StringPosition.library.method name with
  | some m => some (.position m)
  | none => (StringSearch.library.method name).map Method.search

theorem specified (m : Method) :
    Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈
    Properties.standard "String" := by
  cases m with
  | position k => exact StringPosition.specified k
  | search k => exact StringSearch.specified k

def Method.id : Method → ObjectId
  | .position (.one .atIndex) => 23
  | .position (.one .charAt) => 24
  | .position (.one .charCodeAt) => 25
  | .position (.one .codePointAt) => 26
  | .position (.span .slice) => 27
  | .position (.span .substring) => 28
  | .search .endsWith => 29
  | .search .includes => 30
  | .search .indexOf => 31
  | .search .lastIndexOf => 32
  | .search .startsWith => 33

def Method.key (m : Method) := PrimitiveHome.key m.name
def Method.value (m : Method) := Objects.Value.object m.id

def methods : List Method :=
  [.position (.one .atIndex),.position (.one .charAt),.position (.one .charCodeAt),
   .position (.one .codePointAt),.position (.span .slice),.position (.span .substring),
   .search .endsWith,.search .includes,.search .indexOf,.search .lastIndexOf,.search .startsWith]

def origin : ObjectId := 13

def initial : World :=
  let methodsOnly := methods.map (fun m => (m.key,BoxedBrand.link m.id))
  let start := StringScripts.initial.setNode origin (StringScripts.boxPrototype origin methodsOnly)
  {start with nodes := start.nodes ++ List.replicate methods.length {}}

def lookup (h : World) (r : Objects.Value) (m : Method) : Option (Outcome State Objects.Value) := do
  let i ← match r with
    | .object i => some i
    | _ => StringScripts.wrapperPrototype r
  Objects.get getter h i m.key r 3

inductive Lookup (h : World) (m : Method) : Objects.Value → World → Prop where
  | object : Get getter h i m.key (.object i) 3 (.normal m.value,t) → Lookup h m (.object i) t
  | primitive : StringScripts.wrapperPrototype r = some i →
    Get getter h i m.key r 3 (.normal m.value,t) → Lookup h m r t

theorem looked (ok : lookup h r m = some (.normal m.value,t)) : Lookup h m r t := by
  cases r with
  | object => exact .object (get_iff.mpr ok)
  | symbol => exact .primitive (i:=19) rfl (get_iff.mpr ok)
  | primitive =>
    obtain ⟨i,hit,read⟩ := Assign.bind_some_iff.mp ok
    exact .primitive hit (get_iff.mpr read)

inductive Target where
  | binding (name : String)
  | numberPrototype
  deriving Repr, Lean.ToExpr

def Target.base (h : World) : Target → Option ObjectId
  | .binding name => do
    let .object i ← h.extra.read name | none
    return i
  | .numberPrototype => some 10

def borrow (h : World) (dest : Target) (m : Method) : Option World := do
  let i ← dest.base h
  let (.normal fn,t) ← lookup h (.object origin) m | none
  if fn = m.value then
    let (.normal true,u) ← Objects.set getter t i m.key fn (.object i) 3 | none
    return u
  else none

def Borrow (h : World) (dest : Target) (m : Method) (u : World) :=
  ∃ i t, dest.base h = some i ∧ Get getter h origin m.key (.object origin) 3 (.normal m.value,t) ∧
    Objects.Set getter t i m.key m.value (.object i) 3 (.normal true,u)

theorem borrowed (ok : borrow h dest m = some u) : Borrow h dest m u := by
  obtain ⟨i,target,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn t =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨result,write,finish⟩ := Assign.bind_some_iff.mp rest
      split at finish
      next => cases finish;exact ⟨i,t,target,get_iff.mpr hit,set_iff.mpr write⟩
      next => cases finish
    next => cases rest
  next => cases rest

end JsProof.Test262.StringCalls
