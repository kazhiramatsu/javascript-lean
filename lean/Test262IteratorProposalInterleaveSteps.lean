import Test262IteratorProposalInterleaveFields

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInterleave
open Objects
open IteratorProposalSequence (Memory Frame launch home value Launched launched)
open IteratorProposalGroups (values)
open GeneratorMeta (guarded)

structure Program where
  limit : Nat
  method : IteratorProposal.Method
  width : Nat
  commands : List Command
  deriving Repr, Lean.ToExpr

def run (f : Frame) (h : Memory) : List Command → Option Memory
  | [] => some h
  | c::cs => do
    let (id,t) ← perform f h c.op
    guard (observe t id c)
    run f t cs

inductive Steps (f : Frame) : Memory → List Command → Memory → Prop where
  | nil : Steps f h [] h
  | cons {c : Command} {id : ObjectId}
      (call : Performed f h c.op id t) (reads : Observed t id c)
      (rest : Steps f t cs u) : Steps f h (c::cs) u

theorem executed {f h cs z} (ok : run f h cs = some z) : Steps f h cs z := by
  induction cs generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨⟨id,t⟩,invoke,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,assertions,ok⟩ := Assign.bind_some_iff.mp ok
    exact .cons (performed invoke) (observed (guarded assertions)) (ih ok)

def execute (p : Program) : Option Memory := do
  let ns ← values (.count p.limit)
  let (f,t) ← launch home ns p.method (value p.width) .undef
  run f t p.commands

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ ns f t z, values (.count p.limit) = some ns ∧
    Launched home ns p.method (value p.width) .undef f t ∧ Steps f t p.commands z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p with
  | none => rw [hit] at ok; cases ok
  | some z =>
    unfold execute at hit
    obtain ⟨ns,seq,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨f,t⟩,go,ran⟩ := Assign.bind_some_iff.mp hit
    exact ⟨ns,f,t,z,seq,launched go,executed ran⟩

end JsProof.Test262.IteratorProposalInterleave
