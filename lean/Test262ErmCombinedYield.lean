import Test262ErmCombinedScope
import ObjectGeneratorValidate
import ObjectGeneratorResource
import ObjectIteratorResult

/-!
A single yield keeps its synchronously acquired ticket live. A branded next call and the completion record are required to leave the scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


open Generator (Phase)
open Generator.Scope (Saved Boundary)
open IteratorResult (Created create created)

structure Iterator where
  id : ObjectId
  next : ObjectId

/-- Only next is observed on this chain. The generator-specific
    prototype and the common object with next are distinct. -/
def createGen (h : World) : Iterator × World :=
  let (method,m) := ResourceStack.makeFunction false h
  let (p,t) := m.allocate (ResourceStack.plain.put (key "next") (ResourceStack.native method))
  let (q,u) := t.allocate {prototype := some p}
  let (g,z) := u.allocate {prototype := some q}
  (⟨g,method⟩,z)

def Iterator.slots (g : Iterator) (phase : Phase) (i : ObjectId) : Generator.Slots Unit Unit :=
  if i = g.id then .present () phase () else .noState

def resume (g : Iterator) (h : World) (p : Phase) : Option Phase := do
  guard (load .sync h g.id "next" = some (.object g.next))
  let .normal loc := Generator.validate (g.slots p) () (.object g.id) | none
  guard (loc.phase ≠ .completed)
  pure .executing

theorem running {g h p} (ok : resume g h p = some .executing) :
    Reads .sync h g.id "next" (.object g.next) ∧
    Generator.Valid (g.slots p) () (.object g.id) ⟨g.id,p,()⟩ ∧ p ≠ .completed := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨load_iff.mp (gate.mp read),?_,?_⟩
  · exact ⟨rfl,by unfold Iterator.slots; rw [ite_eq_left rfl],by
      intro active
      cases active
      have miss : Generator.validate (g.slots .executing) () (.object g.id) = .typeError := by
        unfold Generator.validate Iterator.slots
        rw [ite_eq_left rfl]
        rfl
      rw [miss] at rest
      cases rest⟩
  · intro closed
    cases closed
    have hit : Generator.validate (g.slots .completed) () (.object g.id) =
        .normal ⟨g.id,.completed,()⟩ := by
      unfold Generator.validate Iterator.slots
      rw [ite_eq_left rfl]
      rfl
    rw [hit] at rest
    cases rest

def saved (x : Ticket) : Saved := ⟨.sync,x.entry⟩

theorem once {x : Ticket} (ok : x.wrapped = false) (before after : List Boundary)
    (live : Boundary.leave ∉ before) :
    Generator.Scope.trace (some (saved x)) before = some ([],some (saved x)) ∧
    Generator.Scope.trace (some (saved x)) (before ++ .leave::after) = some ([x.call],none) := by
  refine ⟨Generator.Scope.retained before live _, Generator.Scope.once ?_ before after live⟩
  unfold saved Ticket.entry
  rw [ok]
  rfl

structure Paused where
  iterator : Iterator
  ticket : Ticket
  result : ObjectId
  env : Env
  heap : World

def pause (m : Method) (f : Frame) : Option Paused := do
  let (g,h) := createGen f.heap
  let .executing ← resume g h .suspendedStart | none
  let (x,u) ← acquire {f with heap := h} "x" .sync (ErmFlow.literal .sync m)
  guard (x.wrapped = false)
  guard (ref u.env u.heap "x" = some x.receiver)
  let (result,t) := create u.heap 0 (.object x.receiver) false
  pure ⟨g,x,result,u.env,t⟩

structure Yielded (m : Method) (f : Frame) (s : Paused) : Prop where
  start : ∃ h u, createGen f.heap = (s.iterator,h) ∧
    resume s.iterator h .suspendedStart = some .executing ∧
    Registered {f with heap := h} "x" .sync (ErmFlow.literal .sync m) s.ticket u ∧
    u.env = s.env ∧ ref u.env u.heap "x" = some s.ticket.receiver ∧
    Created u.heap 0 (.object s.ticket.receiver) false s.result s.heap
  pending : Generator.Scope.take (some (saved s.ticket)) .suspendYield =
    some (none,some (saved s.ticket))
  direct : s.ticket.wrapped = false

theorem yielded {m f s} (ok : pause m f = some s) : Yielded m f s := by
  unfold pause at ok
  obtain ⟨phase,entered,rest⟩ := Assign.bind_some_iff.mp ok
  cases phase <;> try cases rest; done
  obtain ⟨⟨x,u⟩,resource,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,direct,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨⟨_,u,rfl,entered,registered resource,rfl,gate.mp read,created _ _ _ _⟩,rfl,gate.mp direct⟩

end JsProof.Test262.ErmCombined
