import Test262SuperCallsStages

/-!
Forward new.target, but initialize the parent's arguments from the
explicit super argument list. The reflected outer arguments are read
from a separately allocated array before entering the child.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

def reflect (h : World) (vs : List V) : Option World := do
  let .proceed := Constructors.reflectConstructGate .ordinary .ordinary | none
  let (.object id,t) ← ObjectBox.literalArray h vs | none
  guard (decide (ObjectBox.read t id Assign.lengthKey = some (num vs.length)))
  match vs with
  | [] => return t
  | [a,b,c] =>
    guard (decide (ObjectBox.read t id (Assign.indexKey 0) = some a))
    guard (decide (ObjectBox.read t id (Assign.indexKey 1) = some b))
    guard (decide (ObjectBox.read t id (Assign.indexKey 2) = some c))
    return t
  | _ => none

theorem outer_arguments {h t : World} {xs : Triple} (ready : reflect h xs.values = some t) :
    Constructors.reflectConstructGate .ordinary .ordinary = .proceed ∧
    ∃ id, ObjectBox.literalArray h xs.values = some (.object id,t) ∧
      ObjectBox.read t id Assign.lengthKey = some (num 3) ∧
      ObjectBox.read t id (Assign.indexKey 0) = some (num xs.a) ∧
      ObjectBox.read t id (Assign.indexKey 1) = some (num xs.b) ∧
      ObjectBox.read t id (Assign.indexKey 2) = some (num xs.c) := by
  unfold reflect at ready
  obtain ⟨⟨arr,_⟩,lit,ok⟩ := unpack ready
  cases arr <;> try cases ok
  obtain ⟨_,len,ok⟩ := unpack ok
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,ok⟩ := unpack ok
  obtain ⟨_,c,done⟩ := unpack ok
  cases done
  exact ⟨rfl,_,lit,of_decide_eq_true (guarded len),of_decide_eq_true (guarded a),
    of_decide_eq_true (guarded b),of_decide_eq_true (guarded c)⟩

def Forward.base (f : Forward) : Entry :=
  let (target,h) := ObjectBox.generated SuperErrors.initial .undef
  derived (put h "expectedNewTarget" target) (.given f.passed.values) .capture
    (some SuperErrors.initial.nodes.length)

def Forward.verify (f : Forward) (w : World) (self : ObjectId) : Option World := do
  guard (decide (ObjectBox.lookup w "thisValue" = some (.object self)))
  let .object arg ← ObjectBox.lookup w "args" | none
  guard (decide (ObjectBox.read w arg Assign.lengthKey = some (num f.length)))
  guard (decide (ObjectBox.read w arg (Assign.indexKey 0) = some (num f.entries.a)))
  guard (decide (ObjectBox.read w arg (Assign.indexKey 1) = some (num f.entries.b)))
  guard (decide (ObjectBox.read w arg (Assign.indexKey 2) = some (num f.entries.c)))
  let expected ← ObjectBox.lookup w "expectedNewTarget"
  guard (decide (ObjectBox.lookup w "actualNewTarget" = some expected))
  return w

def Forward.test (f : Forward) : Option World := do
  let t ← reflect f.base.heap f.outer.values
  let (self,w) ← Entry.run {f.base with heap := t}
  f.verify w self

def Forward.Observations (f : Forward) (w : World) (self : ObjectId) : Prop :=
  ObjectBox.lookup w "thisValue" = some (.object self) ∧
    ∃ id expected, ObjectBox.lookup w "args" = some (.object id) ∧
      ObjectBox.read w id Assign.lengthKey = some (num f.length) ∧
      ObjectBox.read w id (Assign.indexKey 0) = some (num f.entries.a) ∧
      ObjectBox.read w id (Assign.indexKey 1) = some (num f.entries.b) ∧
      ObjectBox.read w id (Assign.indexKey 2) = some (num f.entries.c) ∧
      ObjectBox.lookup w "expectedNewTarget" = some expected ∧
      ObjectBox.lookup w "actualNewTarget" = some expected

def Forward.Passed (f : Forward) (w : World) :=
  ∃ t self, reflect f.base.heap f.outer.values = some t ∧
    Entry.Constructed {f.base with heap := t} self w ∧ f.Observations w self

variable {f : Forward} {w z : World} {self : ObjectId}

theorem checks_iff : f.verify w self = some z ↔ w = z ∧ f.Observations w self := by
  constructor
  · intro ok
    unfold Forward.verify at ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨args,login,ok⟩ := unpack ok
    cases args <;> try cases ok
    obtain ⟨_,len,ok⟩ := unpack ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨target,expected,ok⟩ := unpack ok
    obtain ⟨_,actual,done⟩ := unpack ok
    cases done
    exact ⟨rfl,of_decide_eq_true (guarded bound),_,target,login,of_decide_eq_true (guarded len),
      of_decide_eq_true (guarded a),of_decide_eq_true (guarded b),of_decide_eq_true (guarded c),
      expected,of_decide_eq_true (guarded actual)⟩
  · rintro ⟨rfl,bound,id,target,login,len,a,b,c,expected,actual⟩
    rw [Forward.verify,decide_eq_true bound,login]
    dsimp only [guard,ite_true,Bind.bind,Option.bind]
    rw [decide_eq_true len,decide_eq_true a,decide_eq_true b,decide_eq_true c,expected]
    dsimp only [guard,ite_true]
    rw [decide_eq_true actual];rfl

theorem forward_iff : f.test = some w ↔ f.Passed w := by
  constructor
  · intro ok
    unfold Forward.test at ok
    obtain ⟨t,ready,ok⟩ := unpack ok
    obtain ⟨⟨self,z⟩,derived,ok⟩ := unpack ok
    obtain ⟨rfl,observed⟩ := checks_iff.mp ok
    exact ⟨t,self,ready,constructed_iff.mp derived,observed⟩
  · rintro ⟨t,self,ready,derived,observed⟩
    exact repack ready (repack (constructed_iff.mpr derived)
      (checks_iff.mpr ⟨rfl,observed⟩))

theorem captured {t : World} {i : ObjectId}
    (ran : Entry.Constructed {f.base with heap := t} i w) :
    ∃ fn start after, f.base.plan.lookup t = (.ok fn,start) ∧
      f.base.plan.construct start fn f.passed.values SuperErrors.initial.nodes.length =
        (.ok i,after) ∧
      ObjectBox.lookup w "actualNewTarget" = some (.object SuperErrors.initial.nodes.length) ∧
      ∃ id, ObjectBox.lookup w "args" = some (.object id) ∧
        w.node id = some (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype f.passed.values) := by
  obtain ⟨fn,start,vs,u,after,lookup,args,_,call,bind,_⟩ := success ran.1
  change (Except.ok f.passed.values,start) = (Except.ok vs,u) at args
  cases args
  refine ⟨fn,start,after,lookup,call,?_⟩
  obtain ⟨proto,_,done⟩ := target_forwarded call
  dsimp only [Plan.ops,Forward.base,derived,Body.run] at done
  cases done
  unfold bindThis at bind
  split at bind
  · cases bind
  · cases bind
    let allocated := (start.allocate {prototype := some proto}).2
    refine ⟨rfl,allocated.nodes.length,rfl,?_⟩
    exact allocated.node_allocate (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype f.passed.values)
end JsProof.Test262.SuperCalls
