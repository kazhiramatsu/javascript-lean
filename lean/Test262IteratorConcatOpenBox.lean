import Test262IteratorConcatOpenMethods

/-!
Object(value) constructs fresh primitive wrappers. A partial descriptor
is applied to four separate prototype objects, leaving the intrinsic
String iterator in place. A successful check needs a normal request on
the actual prepared session.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)

open IteratorInner (privateKey)

def booleanProto := initial.nodes.length
def numberProto := booleanProto+1
def bigintProto := booleanProto+2
def symbolProto := booleanProto+3
def opener := booleanProto+4

def realm : Memory :=
  let o : Object := {prototype := some root}
  {initial with nodes := initial.nodes ++ [o,o,o,o,func]}

def prototype : V → Option ObjectId
  | .primitive (.flag _) => some booleanProto
  | .primitive (.number _) => some numberProto
  | .primitive (.big _) => some bigintProto
  | .primitive (.text _) => some IteratorFrom.stringProto
  | .symbol _ => some symbolProto
  | _ => none

def define (b : Box) (h : Memory) (i : ObjectId) : Option Memory := do
  let o ← h.node i
  let d := Descriptor.data (.object opener) b.writable b.enumerable b.configurable
  let next ← Objects.Properties.define o iteratorKey (Objects.Properties.Fields.full d)
  return h.setNode i next

theorem defined {b h i z} (ok : define b h i = some z) :
    ∃ o next, h.node i = some o ∧
      Objects.Properties.Applied o iteratorKey (Objects.Properties.Fields.full
        (.data (.object opener) b.writable b.enumerable b.configurable)) next ∧
      z = h.setNode i next := by
  obtain ⟨o,atI,rest⟩ := unpack ok
  obtain ⟨next,ran,eq⟩ := unpack rest
  exact ⟨_,_,atI,Objects.Properties.define_iff.mp ran,(Option.some.inj eq).symm⟩

def install (b : Box) := IteratorFrom.each (define b) realm
  [booleanProto,numberProto,bigintProto,symbolProto]

theorem installed_four {b z} (ok : install b = some z) :
    IteratorFrom.Executed (define b) realm [booleanProto,numberProto,bigintProto,symbolProto] z :=
  IteratorFrom.each_iff.mp ok

def record (s : Cell) (i : ObjectId) (v : V) : Cell :=
  let d := s.data
  let d := {d with locals := (privateKey i,false,v)::d.locals}
  match v with
  | .primitive p => {s with data := {d with sequences := (i,[p])::d.sequences}}
  | _ => {s with data := d}

def wrap (h : Memory) (v : V) : Option (V × Memory) := do
  let (.normal i,t) ← Assign.freshBox prototype record h v | none
  return (.object i,t)

theorem wrapped {h v out z} (ok : wrap h v = some (out,z)) :
    ∃ i o, out = .object i ∧ Assign.wrapper prototype v = some o ∧ h.node i = none ∧
      z.node i = some o ∧ localValue z (privateKey i) = some v := by
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal i =>
    cases rest
    unfold Assign.freshBox at ran
    obtain ⟨o,made,eq⟩ := unpack ran
    cases eq
    refine ⟨_,_,rfl,made,h.allocate_fresh o,h.node_allocate _,?_⟩
    have same : (privateKey h.nodes.length == privateKey h.nodes.length) = true := decide_eq_true rfl
    cases v <;>
      change (do let (_,x) ← ((privateKey h.nodes.length,false,_)::(data h).locals).lookup
                     (privateKey h.nodes.length);return x) = _ <;>
      rw [List.lookup_cons,same] <;> rfl
  | _ => cases rest

def arguments : Memory → List Primitive → Option (List V × Memory)
  | h,[] => some ([],h)
  | h,v::vs => do
    let (x,t) := primitive h v
    let (a,u) ← wrap t x
    let (xs,z) ← arguments u vs
    return (a::xs,z)

def make (v : ObjectResult) (h : Memory) : Response :=
  let (fn,t) := IteratorTrace.insert h (.action ⟨none,.step v.done v.value⟩)
  IteratorTrace.allocate t {prototype := some root,properties := [(nextKey,.fresh (.object fn))]}

def actions (b : Box) : Actions :=
  extend ⟨fun _ id => id == opener, fun _ self args h => do
    let .object i := self | none
    guard args.isEmpty
    let v ← localValue h (privateKey i)
    let o ← h.node i
    guard (decide (prototype v = o.prototype))
    return make b.value h⟩ IteratorInner.methodEffects

def boxed (b : Box) : Option Memory := do
  let h ← install b
  let (vs,t) ← arguments h b.args
  let (s,u) ← begin (actions b) t vs
  let (_, .normal (.object _),z) ← ask (actions b) s u .next | none
  return z

theorem normal {b z} (ok : boxed b = some z) :
    ∃ h vs t s u next i, install b = some h ∧ arguments h b.args = some (vs,t) ∧
      begin (actions b) t vs = some (s,u) ∧
      IteratorConcat.Asked (actions b) s u .next next (.normal (.object i),z) := by
  obtain ⟨h,updated,rest⟩ := unpack ok
  obtain ⟨⟨vs,t⟩,args,rest⟩ := unpack rest
  obtain ⟨⟨s,u⟩,began,rest⟩ := unpack rest
  obtain ⟨⟨next,exit,k⟩,ran,eq⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | object i => cases eq;exact ⟨_,_,_,_,_,_,_,updated,args,began,IteratorConcat.asked ran⟩
    | _ => cases eq
  | _ => cases eq
end JsProof.Test262.IteratorConcatOpen
