import Test262ChainRejectionHistory
import Test262PromiseSpecTheorems

/-! Independent statement rules for the optional member script, parameterized by the ordinary object operations. Every comparison resumes at its own continuation. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

abbrev Effects := List (AsyncEdge.Op Tag)

inductive Begin (p : Program) : Data → Effects → Prop
  | start {i h} : basePromise initial "d" = some (i,h) → read h 2 "then" (.object 4) = some () →
      Begin p {heap := h,handles := [(i,0)]}
        [.alloc,.settle 0 (fulfilled (datum p.init)),.alloc,.alloc,.settle 2 Async.unitResult,
          .on 2 .a,.alloc,.on 1 .done]

theorem begin_iff {p d ops} : launch p = some (d,ops) ↔ Begin p d ops := by
  constructor
  · intro h
    unfold launch at h
    obtain ⟨⟨i,hp⟩,origin,h⟩ := AsyncEdge.bind_some h
    change (read hp 2 "then" (.object 4) >>= fun _ =>
      some (({ heap := hp,handles := [(i,0)] } : Data),([.alloc,.settle 0 (fulfilled (datum p.init)),
        .alloc,.alloc,.settle 2 Async.unitResult,.on 2 .a,.alloc,.on 1 .done] : Effects))) = _ at h
    obtain ⟨u,method,h⟩ := AsyncEdge.bind_some h
    cases u
    cases h
    exact .start origin method
  · intro h
    cases h with
    | start found method =>
      unfold launch
      apply GeneratorMeta.repack found
      apply GeneratorMeta.repack (cut _ _)
      exact GeneratorMeta.repack method rfl

/-- The statement following a successful comparison. The relational
member cases always subscribe to a new promise carrying the lookup result.
The preceding rejected receiver has a distinct identity. -/
inductive Continue (p : Program) (f : Nat) (s : Data) : Tag → Data → Effects → Prop
  | direct {id h} : s.handles = [(id,0)] → subscribed s.heap "d" id = some h →
      Continue p f s .a {s with heap := h,handles := [(id,0)]} [.on 0 .d]
  | resolved {id v h} : putAndRead s.heap "x" p.x false p.xRead = some (id,v,h) →
      Continue p f s .d {s with heap := h,handles := s.handles ++ [(id,f)]}
        [.alloc,.settle f Async.unitResult,.alloc,.settle (f+1) (fulfilled v),.on (f+1) .x]
  | rejected {id v h} : putAndRead s.heap "y" p.y true p.yRead = some (id,v,h) →
      Continue p f s .x {s with heap := h,handles := s.handles ++ [(id,f)]}
        [.alloc,.settle f (.rejected Async.undef),.alloc,.settle (f+1) (fulfilled v),.on (f+1) .y]
  | inherited {id u h} : basePromise s.heap "e" = some (id,u) → subscribed u "e" id = some h →
      Continue p f s .y {s with heap := h,handles := s.handles ++ [(id,f)]}
        [.alloc,.settle f (fulfilled (datum p.last)),.on f .e]
  | finish : Continue p f s .e s [.settle 1 Async.unitResult]

theorem continue_iff {p f s tag t ops} :
    advance p f s tag = some (t,ops) ↔ Continue p f s tag t ops := by
  constructor
  · intro run
    cases tag with
    | a =>
      rw [advance] at run
      cases eq : s.handles with
      | nil => rw [eq] at run; cases run
      | cons pair rest =>
        obtain ⟨i,n⟩ := pair
        cases rest with
        | cons => rw [eq] at run; cases n <;> cases run
        | nil =>
          cases n with
          | succ => rw [eq] at run; cases run
          | zero =>
            rw [eq] at run
            obtain ⟨h,sub,run⟩ := AsyncEdge.bind_some run
            cases run
            exact .direct eq sub
    | d =>
      rw [advance,member] at run
      obtain ⟨⟨i,v,h⟩,get,run⟩ := AsyncEdge.bind_some run
      cases run
      exact .resolved get
    | x =>
      rw [advance,member] at run
      obtain ⟨⟨i,v,h⟩,get,run⟩ := AsyncEdge.bind_some run
      cases run
      exact .rejected get
    | y =>
      rw [advance] at run
      obtain ⟨⟨i,u⟩,make,run⟩ := AsyncEdge.bind_some run
      obtain ⟨h,sub,run⟩ := AsyncEdge.bind_some run
      cases run
      exact .inherited make sub
    | e => cases run; exact .finish
    | done => cases run
  · intro step
    cases step with
    | direct eq sub =>
      rw [advance,eq]
      exact GeneratorMeta.repack sub rfl
    | resolved get => rw [advance,member,get]; rfl
    | rejected get => rw [advance,member,get]; rfl
    | inherited make sub =>
      rw [advance]
      apply GeneratorMeta.repack make
      exact GeneratorMeta.repack sub rfl
    | finish => rfl

end JsProof.Test262.ChainRejection
