import Test262RegExpFlagErrorSetup
import Test262RegExpMark

/-! Getter definitions for §22.2.4.1. Descriptors and getter functions
are fresh objects. Reuse the actual OrdinaryDefineOwnProperty and
ToPropertyDescriptor operations and check the receiver identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpAccessor
open Objects
open RegExpFlagError (Target getterField fn initial)
open RegExpMatch (resolve Resolved resolved)
open RegExpAttributes (method)
open StringScripts (World State proto)

inductive Site where
  | ctor | source | flags
  deriving DecidableEq, Lean.ToExpr

def Site.key : Site → Key
  | .ctor => SpeciesConstructor.ctorKey
  | .source => RegExpConstructor.sourceKey
  | .flags => Strings.Protocol.flags

structure Definition where
  site : Site
  throws : Target
  deriving Lean.ToExpr

abbrev Methods := List (ObjectId × Target)

def lookup (ms : Methods) (id : ObjectId) :=
  (ms.find? fun p => p.1 == id).map Prod.snd

theorem added (ms : Methods) (i : ObjectId) (target : Target) :
    lookup ((i,target) :: ms) i = some target := by
  rw [lookup,List.find?_cons]
  dsimp only
  rw [show (i == i) = true from Nat.beq_refl _];rfl

def receiver := initial.nodes.length
def first := initial.allocate (proto 0)
def field (h : World) := (PrimitiveHome.key "get",Descriptor.fresh (.object (h.nodes.length+1)))

def fields (h : World) := proto 0 [field h]

structure Allocated (h : World) (attr id : ObjectId) (u : World) : Prop where
  made : getterField h = (attr,id,u)
  attrFresh : h.node attr = none
  idFresh : (h.allocate (fields h)).2.node id = none
  descriptor : u.node attr = some (fields h)
  function : u.node id = some fn
  idOf : id = h.nodes.length+1

theorem allocated (h : World) :
    Allocated h (getterField h).1 (getterField h).2.1 (getterField h).2.2 := by
  have size : (h.allocate (fields h)).2.nodes.length = h.nodes.length+1 := by
    change (h.nodes ++ [fields h]).length = _
    rw [List.length_append];rfl
  have fresh := (h.allocate (fields h)).2.allocate_fresh fn
  have installed := (h.allocate (fields h)).2.node_allocate fn
  change (h.allocate (fields h)).2.node (h.allocate (fields h)).2.nodes.length = none at fresh
  change ((h.allocate (fields h)).2.allocate fn).2.node (h.allocate (fields h)).2.nodes.length =
    some fn at installed
  rw [size] at fresh installed
  exact ⟨rfl,h.allocate_fresh (fields h),fresh,
    Heap.allocate_preserves (h.node_allocate (fields h)) fn,installed,rfl⟩

def hooks (ms : Methods) : Properties.Hooks State :=
  ⟨StringScripts.getter,fun _ i => (lookup ms i).isSome⟩

def define (ms : Methods) (h : World) (d : Definition) : Option (Methods × World) := do
  let (attr,id,t) := getterField h
  let next := (id,d.throws) :: ms
  if resolve h method then
    let (.normal (.object i),u) ← Properties.defineProperty .object (hooks next)
      t 3 (.object receiver) d.site.key (.object attr) | none
    if i = receiver then return (next,u) else none
  else none

structure Defined (ms : Methods) (h : World) (d : Definition) (next : Methods) (u : World) : Prop where
  methodRead : Resolved h method
  step : ∃ attr id t, Allocated h attr id t ∧ next = (id,d.throws) :: ms ∧
    lookup next id = some d.throws ∧
    Properties.defineProperty .object (hooks next) t 3 (.object receiver) d.site.key
      (.object attr) = some (.normal (.object receiver),u)

theorem defined (ok : define ms h d = some (next,u)) : Defined ms h d next u := by
  unfold define at ok
  dsimp only at ok
  split at ok
  next path =>
    obtain ⟨⟨result,t⟩,sent,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next i _ eq =>
      cases eq
      split at done
      next same =>
        subst i
        cases done
        exact ⟨resolved path,_,_,_,allocated h,rfl,added ..,sent⟩
      next => cases done
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpAccessor
