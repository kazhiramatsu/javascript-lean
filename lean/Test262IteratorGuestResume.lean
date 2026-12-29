import Test262IteratorGuestCreate
import ObjectIsArray

/-! Resume a recorded helper. Keep intrinsic result allocation
separate from selection of the next or return function. A result's
prototype is never used to infer its fields or a receiver's brand. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuest
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response Registers Frame data work commit root)
open IteratorRealms (Side)
open IteratorForeign (access Read read)
open Iteration.Helper (Machine Request phase resume resume_iff Resumed)
open Assignment.Closing (Hooks)

def machine (r : Side) (ops : Hooks Cell) (id : ObjectId) (f : Frame) : Machine Registers :=
  ⟨ops,r.atId root,f.outer,work ops id f⟩

def request (r : Side) (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) :
    Option Response := do
  let f ← (data h).frames.lookup id
  guard (decide (f.outer.iterator < id))
  let reply ← resume (machine r ops id f) (phase h f.phase) q
  let saved ← (data reply.2).frames.lookup id
  return commit id h.extra.phase reply saved

theorem request_main (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) :
    request .main ops h id q = IteratorTrace.dispatch ops h id q := rfl

def Requested (r : Side) (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request)
    (out : Response) :=
  ∃ f reply saved, (data h).frames.lookup id = some f ∧ f.outer.iterator < id ∧
    Resumed (machine r ops id f) (phase h f.phase) q reply ∧
    (data reply.2).frames.lookup id = some saved ∧ out = commit id h.extra.phase reply saved

theorem requested {r ops h id q out} (ok : request r ops h id q = some out) :
    Requested r ops h id q out := by
  obtain ⟨f,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,c,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨g,d,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨f,z,g,a,of_decide_eq_true (guarded b),resume_iff.mp c,d,rfl⟩

abbrev Goal := IteratorFrom.ObjectResult

def observe (r : Side) (ops : Hooks Cell) (h : Memory) (i : ObjectId) (q : Request) (g : Goal) :
    Option Memory := do
  let out ← request r ops h i q
  guard (!(data out.2).invalid)
  guard (IteratorLive.expect (.fields g) out)
  return out.2

def Observed (r : Side) (ops : Hooks Cell) (h : Memory) (i : ObjectId)
    (q : Request) (g : Goal) (u : Memory) :=
  ∃ v, Requested r ops h i q (v,u) ∧ (data u).invalid = false ∧
    IteratorLive.Expected (.fields g) (v,u) ∧
    ∀ b : Arrays.Brands Cell, Arrays.Classifies b u (.primitive g.value) (.normal false)

theorem observed {r ops h i q g u} (ok : observe r ops h i q g = some u) :
    Observed r ops h i q g u := by
  obtain ⟨⟨v,t⟩,called,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,clean,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,checked,eq⟩ := Assign.bind_some_iff.mp more
  cases eq
  exact ⟨v,requested called,IteratorTrace.false_of_guard clean,
    IteratorLive.expected (guarded checked),fun _ => .primitive⟩

def direct (r : Side) (ops : Hooks Cell) (h : Memory) (i : ObjectId) (g : Goal) :
    Option Memory := do
  guard (access h i Keyed.Constructor.nextKey (.object (r.atId IteratorTrace.nextFn)))
  observe r ops h i .next g

def Direct (r : Side) (ops : Hooks Cell) (h : Memory) (i : ObjectId) (g : Goal) (u : Memory) :=
  Read h i Keyed.Constructor.nextKey (.object (r.atId IteratorTrace.nextFn)) ∧
    Observed r ops h i .next g u

theorem direct_ok {r ops h i g u} (ok : direct r ops h i g = some u) : Direct r ops h i g u := by
  obtain ⟨_,got,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨read (guarded got),observed ran⟩

end JsProof.Test262.IteratorGuest

/-! Repeated execution retains the heap across rows and requests.
The sequence of expected values has its own literal and iterator.
It is never used to construct the iterator being observed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuest

open IteratorTrace (Memory)

def loop {α : Type} (f : α → Memory → Option Memory) : List α → Memory → Option Memory
  | [],h => some h
  | a :: tail,h => do
    let t ← f a h
    loop f tail t

inductive Each {α : Type} (p : α → Memory → Memory → Prop) : List α → Memory → Memory → Prop where
  | nil : Each p [] h h
  | cons : p a h t → Each p tail t u → Each p (a :: tail) h u

theorem each {α : Type} {p : α → Memory → Memory → Prop} {f : α → Memory → Option Memory}
    (step : ∀ {a h t}, f a h = some t → p a h t) {xs h u}
    (ok : loop f xs h = some u) : Each p xs h u := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons a as ih =>
    rw [loop] at ok
    obtain ⟨t,ran,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (step ran) (ih rest)

end JsProof.Test262.IteratorGuest
