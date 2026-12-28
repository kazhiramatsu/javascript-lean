import Test262ResourceEffectParse
import Test262EditRealm

/-! Capture only the statically bound identifiers. Script vars are properties of the real global. Function vars use a separate, unreachable record. The function and getter tables are immutable during disposal, even if a variable holding a function is reassigned. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

structure Env where
  family : Family
  scope : ObjectId
  functions : List (ObjectId × Code) := []
  getters : List (ObjectId × Getter) := []
  errorClass : Option ObjectId := none

structure Frame where
  env : Env
  heap : World

def realm (k : Family) : World :=
  let h := ResourceNewTarget.start k
  let g := (h.node 2).getD {}
  let a := ((Arrays.build (some 0) 0 []).put (key "constructor") (native 30)).put (key "push") (native 36)
  let t := (h.setNode 2 ((g.put (key "SuppressedError") (native 38)).put (key "Error") (native 40))).setNode
    31 (a.put (key "slice") (native 37))
  let t := t.setNode 18 ((ResourceStack.ctor 11).put (key "all") (native 42))
  let s := {t.extra.store with functions := [36,37,38,40,42] ++ t.extra.store.functions}
  let suppressed : Object := {prototype := some 41}
  {nodes := t.nodes ++ [ResourceStack.fn,ResourceStack.fn,ResourceStack.ctor 39,
     suppressed.put (key "constructor") (native 38),ResourceStack.ctor 41,
     ResourceStack.prototypeOf 40,ResourceStack.fn]
   extra := {t.extra with store := s}}

def lookup (env : Env) (h : World) (name : String) : Option V := do
  let o ← h.node env.scope
  guard (o.own (key name)).isSome
  load env.family h env.scope name

def ref (env : Env) (h : World) (name : String) : Option ObjectId := do
  let .object i ← lookup env h name | none
  return i

theorem looked_up {env h name v} (ok : lookup env h name = some v) :
    (∃ o d, h.node env.scope = some o ∧ o.own (key name) = some d) ∧
    Reads env.family h env.scope name v := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,exists_,last⟩ := Assign.bind_some_iff.mp rest
  cases slot : o.own (key name) with
  | none => rw [slot] at exists_; cases exists_
  | some d => exact ⟨⟨o,d,node,slot⟩,load_iff.mp last⟩

def put (env : Env) (h : World) (i : ObjectId) (field : String) (v : V) : Option World :=
  ResourceNewTarget.write env.family h i field v

def assign (f : Frame) (name : String) (v : V) : Option Frame := do
  let h ← GlobalVar.place f.env.scope f.heap (key name) v
  return {f with heap := h}

def addClosure (f : Frame) (c : Code) : ObjectId × Frame :=
  let (i,t) := makeFunction c.async f.heap
  (i,⟨{f.env with functions := (i,c)::f.env.functions},t⟩)

def addGetter (f : Frame) (g : Getter) : ObjectId × Frame :=
  let (i,t) := makeFunction false f.heap
  (i,⟨{f.env with getters := (i,g)::f.env.getters},t⟩)

def searchCode {α : Type} (i : ObjectId) : List (ObjectId × α) → Option α
  | [] => none
  | (k,v)::rest => if k = i then some v else searchCode i rest

def callback (env : Env) (h : World) (i : ObjectId) : Option Code := do
  guard (callable h i)
  if let some owner := h.extra.store.origin i then
    return ← (← searchCode owner env.getters).result
  searchCode i env.functions

theorem closure (f : Frame) (c : Code) :
    let (i,t) := addClosure f c
    f.heap.node i = none ∧ callable t.heap i = true ∧
    searchCode i t.env.functions = some c ∧ t.heap.extra.stacks = f.heap.extra.stacks := by
  obtain ⟨free,found,same,_⟩ := ResourceStack.marked c.async f.heap
  exact ⟨free,found,ite_eq_left rfl,same⟩

def declare (id : ObjectId) : List String → World → Option World
  | [],h => some h
  | n::ns,h => do declare id ns (← GlobalVar.introduce id h (key n))

def hoist : List Op → Frame → Option Frame
  | [],f => some f
  | .functionDef name c :: ops,f => do
    let (i,t) := addClosure f c
    hoist ops (← assign t name (.object i))
  | _ :: ops,f => hoist ops f

def initial (p : Program) : Option Frame := do
  let h := realm p.family
  let (id,t) := if p.awaited then h.allocate {} else (2,h)
  let t ← declare id p.names t
  hoist p.ops ⟨{family := p.family,scope := id},t⟩

def errorClass (f : Frame) : Option Frame := do
  guard f.env.errorClass.isNone
  let k := f.env.family
  guard (load k f.heap 2 "Error" = some (.object 40))
  guard (load k f.heap 40 "prototype" = some (.object 41))
  let (c,t) := ResourceNewTarget.allocateCtor f.heap 40 41 false
  return ⟨{f.env with errorClass := some c},t⟩

def exception (env : Env) (h : World) : Option (V × World) := do
  let id ← env.errorClass
  let .object proto ← load env.family h id "prototype" | none
  let (i,t) := ResourcePromise.makeError proto h
  return (.object i,t)

end JsProof.Test262.ResourceEffect
