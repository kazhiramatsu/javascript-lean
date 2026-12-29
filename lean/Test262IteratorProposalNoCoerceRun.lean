import Test262IteratorProposalGenerator

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalNoCoerce
open Objects
open GeneratorMeta (V key guarded)
open IteratorProposalGenerator (Memory Cell Expression prepare Ready ready eval context)
open IteratorProposalValidation (request)
open IteratorPlan (staticRead static_get)
open Iteration.Proposal (start Started start_iff validate)

structure Trial where
  method : IteratorProposal.Method
  first : Expression
  second : Expression
  typeError : Bool
  converted : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  trials : List Trial
  deriving Repr, Lean.ToExpr

def trial (i : ObjectId) (h : Memory) (c : Trial) : Option Memory := do
  guard (decide (staticRead h i (key c.method.name) = some (.object c.method.id)))
  let (a,t) ← eval h c.first
  let (b,u) ← eval t c.second
  let args := request c.method a b
  guard (decide (validate args = .reject .typeError))
  let (.typeError,v) ← start (context i) u args (.object i) | none
  guard (decide (c.typeError = true ∧ v.extra.invalid = false ∧
    v.extra.closed = h.extra.closed + 1 ∧ v.extra.converted = false ∧ v.extra.converted = c.converted))
  return v

def Tested (i : ObjectId) (h : Memory) (c : Trial) (z : Memory) :=
  (∀ ops : Calls Cell, Get ops h i (key c.method.name) (.object i) h.nodes.length
    (.normal (.object c.method.id),h)) ∧
  ∃ a t b u, eval h c.first = some (a,t) ∧ eval t c.second = some (b,u) ∧
    validate (request c.method a b) = .reject .typeError ∧
    Started (context i) u (request c.method a b) (.object i) (.typeError,z) ∧
    c.typeError = true ∧ z.extra.invalid = false ∧ z.extra.closed = h.extra.closed + 1 ∧
    z.extra.converted = false ∧ z.extra.converted = c.converted

theorem tested {i h c z} (ok : trial i h c = some z) : Tested i h c z := by
  unfold trial at ok
  obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,t⟩,left,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,right,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,bad,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨exit,v⟩,opened,ok⟩ := Assign.bind_some_iff.mp ok
  cases exit with
  | typeError =>
    obtain ⟨_,observed,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨static_get (of_decide_eq_true (guarded found)),a,t,b,u,left,right,
      of_decide_eq_true (guarded bad),start_iff.mp opened,of_decide_eq_true (guarded observed)⟩
  | _ => cases ok

def run (i : ObjectId) : Memory → List Trial → Option Memory
  | h,[] => some h
  | h,c::cs => (trial i h c).bind fun t => run i t cs

inductive Tests (i : ObjectId) : Memory → List Trial → Memory → Prop where
  | nil : Tests i h [] h
  | cons : Tested i h c t → Tests i t cs z → Tests i h (c::cs) z

theorem ran {i h cs z} (ok : run i h cs = some z) : Tests i h cs z := by
  induction cs generalizing h with
  | nil => cases ok; exact .nil
  | cons c cs ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (tested one) (ih rest)

theorem count {i h cs z} (obs : Tests i h cs z) :
    z.extra.closed = h.extra.closed + cs.length := by
  induction obs with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,closed,_⟩ := first
    rw [ih,closed,Nat.add_assoc,Nat.add_comm 1,List.length_cons]

def execute (p : Program) : Option Memory := do
  let (i,h) ← prepare
  run i h p.trials

def check (p : Program) := (execute p).isSome

def Verified (p : Program) := ∃ i h z, Ready i h ∧ Tests i h p.trials z ∧
    z.extra.closed = p.trials.length

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : execute p with
  | none => rw [done] at ok; cases ok
  | some z =>
    unfold execute at done
    obtain ⟨⟨i,h⟩,made,rest⟩ := Assign.bind_some_iff.mp done
    refine ⟨i,h,z,ready made,ran rest,?_⟩
    obtain ⟨_,_,eq⟩ := ready made
    rw [count (ran rest),eq]
    exact Nat.zero_add _

end JsProof.Test262.IteratorProposalNoCoerce
