import Test262RegExpIndexViewCall

/-! The indices result is the first allocation after the exec
array. An ordinary Get must expose that very identity. In the
absence of d, no indices object or pair may be allocated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
open Objects
open RegExpSteps (ops)
open RegExpCore (Hit)
open RegExpTerminal (ranges)
open RegExpIndices (attach Attached key)
open RegExpMatch (Lookup)
open StringScripts (World)

structure Reply where
  id : ObjectId
  container : Option ObjectId
  heap : World

def publish (x : Input) (a : Hit) : Option Reply :=
  let (i,h) := result x a
  if x.indexed then do
    let t ← attach ops.arrayPrototype x.subject i (ranges x.code a) h
    if (Lookup.mk i key (.object h.nodes.length)).check t then
      return ⟨i,some h.nodes.length,t⟩
    else none
  else some ⟨i,none,h⟩

def invoke (x : Input) : Option Reply :=
  if eligible x then do
    let a ← x.code.seek x.subject .posZero
    publish x a
  else none

inductive Published (x : Input) (a : Hit) : Reply → Prop where
  | ordinary : x.indexed = false →
      Published x a ⟨(result x a).1,none,(result x a).2⟩
  | indexed : x.indexed = true →
      Attached ops.arrayPrototype x.subject (result x a).1 (ranges x.code a) (result x a).2 t →
      (Lookup.mk (result x a).1 key (.object (result x a).2.nodes.length)).Read t →
      Published x a ⟨(result x a).1,some (result x a).2.nodes.length,t⟩

def Executed (x : Input) (r : Reply) := ∃ a, Invoked x a ∧ Published x a r

theorem published (yes : publish x a = some r) : Published x a r := by
  dsimp only [publish] at yes
  split at yes
  next on =>
    obtain ⟨t,created,tail⟩ := Assign.bind_some_iff.mp yes
    split at tail
    next exposed =>
      cases tail
      exact .indexed on (RegExpIndices.attached created) (Lookup.read exposed)
    next => cases tail
  next off =>
    cases yes
    exact .ordinary (Bool.eq_false_iff.mpr off)

theorem executed (yes : invoke x = some r) : Executed x r := by
  unfold invoke at yes
  split at yes
  next good =>
    obtain ⟨a,hit,done⟩ := Assign.bind_some_iff.mp yes
    exact ⟨a,invoked good hit,published done⟩
  next => cases yes

theorem Executed.issued {x : Input} {r : Reply} (run : Executed x r) (bound : r.container = some j) :
    x.indexed = true ∧ j = r.id + 1 ∧
    (Lookup.mk r.id key (.object j)).Read r.heap := by
  obtain ⟨a,_,data⟩ := run
  cases data with
  | ordinary => cases bound
  | indexed yes _ read =>
    cases bound
    refine ⟨yes,?_,read⟩
    dsimp only [result,Heap.allocate]
    rw [List.length_append,List.length_singleton]

end JsProof.Test262.RegExpIndexView
