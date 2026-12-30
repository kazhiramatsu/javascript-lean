import ObjectIntlPlainNumberLayout

/-!
Public format getters and calls on jointly allocated instances.
A one-formatter script initializes slot 10 and captures it on first read.
A two-formatter script initializes both 10 and 11 before either access.
The second allocation and both caches leave each other's capture alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainNumber
open Values (Text)
open Bound (State Fallback)
open Format (formatKey formatSlot method holder)

structure Frame where
  heap : State
  plans : ObjectId → Option Plan

def initial (p q : Plan) : Frame :=
  ⟨⟨[{},{},{},holder,{prototype:=some 0},p.bag,q.bag,{},{},{prototype:=some 4}],{}⟩,fun _ => none⟩

def make (p : Plan) (a : Frame) : Frame :=
  let (i,h) := Bound.create .number 3 a.heap
  ⟨h,Bound.update a.plans i p⟩

def bindAt (i : ObjectId) (a : Frame) : Frame :=
  ⟨(Bound.remember .number 4 i a.heap).2,a.plans⟩

def invoke (w : Frame) (f : ObjectId) (x : Round.Decimal) : Option Text := do
  let some (.number,i) := w.heap.extra.captures f | none
  let p ← w.plans i
  render english p x

def Construct (p : Plan) (j i : ObjectId) (a w : Frame) : Prop :=
  (∀ call, Digits.Access.Walk call a.heap j p.bag (Options.names .number)) ∧ Setup p ∧
  w = make p a ∧ a.heap.node i = none ∧ w.heap.node i = some {prototype:=some 3} ∧
  w.plans i = some p ∧ w.heap.extra.instances i = some ⟨.number,none⟩

def Access (i f : ObjectId) (a w : Frame) := ∀ legacy fallback,
  Get (method legacy fallback) a.heap i formatKey (.object i) 2 (.normal (.object f),w.heap)

structure CallsOn (p : Plan) (i f : ObjectId) (a w : Frame) : Prop where
  get : Access i f a w
  again : Access i f w w
  target : w.heap.node f = some {prototype:=some 4}
  receiver : w.heap.extra.captures f = some (.number,i)
  slots : w.plans i = some p
  returns : ∀ x, invoke w f x = render english p x
  correct : ∀ x s, invoke w f x = some s → FormatOf english p x s

variable {p : Plan} {i j f : ObjectId} {a w : Frame}

theorem construct (root : a.heap.node 0 = some {}) (bag : a.heap.node j = some p.bag)
    (addr : a.heap.nodes.length = i) : Construct p j i a (make p a) := by
  cases addr
  obtain ⟨fresh,node,inst⟩ := Bound.created .number 3 a.heap
  exact ⟨fun call => options call root bag,setup p,rfl,fresh,node,Bound.self _ _ _,inst⟩

theorem access (proto : a.heap.node 3 = some holder)
    (node : a.heap.node i = some {prototype:=some 3})
    (hit : ∀ legacy fallback, Bound.getter .number 4 legacy fallback (.object i) a.heap =
      (.normal (.object f),w.heap)) : Access i f a w := by
  intro legacy fallback
  refine ⟨some ⟨3,formatSlot⟩,.parent node rfl rfl (.own proto (Object.own_put _ _ _)),?_⟩
  rw [← hit legacy fallback]
  exact Read.getter (g:=9)

theorem called (proto : a.heap.node 3 = some holder)
    (node : a.heap.node i = some {prototype:=some 3})
    (ready : a.heap.extra.instances i = some ⟨.number,none⟩)
    (plan : a.plans i = some p) (addr : a.heap.nodes.length = f) :
    CallsOn p i f a (bindAt i a) := by
  cases addr
  obtain ⟨_,fn,cache,cap,_,_⟩ := Bound.remembered .number 4 i a.heap
  have result (x : Round.Decimal) : invoke (bindAt i a) a.heap.nodes.length x =
      render english p x := by
    unfold invoke
    change (match (Bound.remember .number 4 i a.heap).2.extra.captures
      (Bound.remember .number 4 i a.heap).1 with
      | some (.number,k) => a.plans k >>= fun sel => render english sel x
      | _ => none) = _
    change (Bound.remember .number 4 i a.heap).2.extra.captures
      (Bound.remember .number 4 i a.heap).1 = some (.number,i) at cap
    rw [cap]
    change (a.plans i >>= fun sel => render english sel x) = _
    rw [plan]; rfl
  refine ⟨access proto node (Bound.first ready _),access ?_ ?_ (Bound.reused cache _),fn,
    cap,plan,result,fun x s h => formatted ((result x).symm.trans h)⟩
  · exact Heap.allocate_preserves proto {prototype:=some 4}
  · exact Heap.allocate_preserves node {prototype:=some 4}

def single (p : Plan) := make p (initial p .usual)
def both := make .percent (make .usual (initial .usual .percent))

theorem one (p : Plan) :
    Construct p 5 10 (initial p .usual) (single p) ∧
    CallsOn p 10 11 (single p) (bindAt 10 (single p)) :=
  ⟨construct rfl rfl rfl,called rfl rfl rfl rfl rfl⟩

theorem two :
    let a := initial .usual .percent
    let b := bindAt 10 both
    let c := bindAt 11 b
    Construct .usual 5 10 a (make .usual a) ∧ Construct .percent 6 11 (make .usual a) both ∧
    CallsOn .usual 10 12 both b ∧ CallsOn .percent 11 13 b c ∧
    Access 10 12 c c ∧ c.heap.extra.captures 12 = some (.number,10) ∧ c.plans 10 = some .usual :=
  ⟨construct rfl rfl rfl,construct rfl rfl rfl,called rfl rfl rfl rfl rfl,
    called rfl rfl rfl rfl rfl,access rfl rfl (Bound.reused rfl 4),rfl,rfl⟩

end JsProof.Objects.Intl.PlainNumber
