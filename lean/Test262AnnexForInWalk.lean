import Test262AnnexForInHead

/-!
An actual ForInIterator walk visits the property keys. Every emitted key is written to a before the body, and the body cannot mutate the object or run the initializer again. The invariant applies to all successful walks, independent of the fuel bound and even on other heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexForIn
open Objects (Heap)
open Objects.ForIn (Cursor Walk run start sound)
open Values (Text)
open GeneratorMeta (ascii)

def next (count : Bool) (x : Text) (h : Heap Locals) :=
  let s := put h.extra (.primitive (.text x))
  {h with extra := if count then {s with iterations := s.iterations+1} else s}

def step (count : Bool) : Objects.ForIn.Body Locals := fun x h => do
  guard (!count || decide (h.extra.iterations+1 ≤ 2^53))
  pure (next count x h)

def rebound (initial : V) : List Text → V
  | [] => initial
  | k::ks => rebound (.primitive (.text k)) ks

structure Preserved (count : Bool) (h : Heap Locals) (ks : List Text) (t : Heap Locals) :
    Prop where
  heap : t.nodes = h.nodes
  stored : t.extra.stored = h.extra.stored
  effects : t.extra.effects = h.extra.effects
  iterations : t.extra.iterations = h.extra.iterations + (if count then ks.length else 0)
  last : t.extra.current = rebound h.extra.current ks

theorem preserve {count h c ks t} (w : Walk (step count) h c ks t) :
    Preserved count h ks t := by
  induction w with
  | done _ => cases count <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | skip _ _ ih => exact ih
  | @emit h c k nextCursor u ks t _ ok _ ih =>
    have eq : u = next count k h := by
      obtain ⟨⟨⟩,_,last⟩ := GeneratorMeta.unpack ok
      exact (Option.some.inj last).symm
    subst u
    obtain ⟨pool,stored,effects,iterations,last⟩ := ih
    refine ⟨pool,?_,?_,?_,?_⟩
    · cases count <;> exact stored
    · cases count <;> exact effects
    · cases count
      · exact iterations
      · change t.extra.iterations = h.extra.iterations + (ks.length + 1)
        change t.extra.iterations = h.extra.iterations + 1 + ks.length at iterations
        rw [iterations,Nat.add_assoc,Nat.add_comm 1]
    · cases count <;> exact last

def enumerate (p : Form) := run (step p.countBody) 10 (prepare p) (start 0)

structure Result (p : Form) (ks : List Text) (t : Heap Locals) : Prop where
  head : Head p (prepare p)
  walk : Walk (step p.countBody) (prepare p) (start 0) ks t
  once : ks.Nodup
  heap : t.nodes = (prepare p).nodes
  saved : t.extra.stored = (if p.capture then seeded p.seed else .undef)
  effects : t.extra.effects = writes p.seed
  iterations : t.extra.iterations = if p.countBody then ks.length else 0
  last : t.extra.current = rebound (seeded p.seed) ks

theorem finished {p ks t} (ok : enumerate p = some (ks,t)) : Result p ks t := by
  have w := sound ok
  obtain ⟨heap,stored,effects,iterations,last⟩ := preserve w
  obtain ⟨x,y,z,zero⟩ := prepared p
  refine ⟨prepare_iff.mp rfl,w,w.once,heap,stored.trans y,effects.trans z,?_,?_⟩
  · rw [iterations,zero,Nat.zero_add]
  · rw [last,x]

end JsProof.Test262.AnnexForIn
