import Test262IteratorProposalExponentRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalExponent
open Objects
open Objects.Compound.Power (Engine Inputs)
open IteratorTrace (helperProto)
open IteratorProposalGenerator (Memory Cell context rangeId prepare Ready ready)
open IteratorPlan (static_get)
open Iteration.Proposal (Started start_iff Fault)
open Iteration.Guard (Prepared)
open GeneratorMeta (key guarded)

def Read (h : Memory) (i : ObjectId) (k : Key) (j : ObjectId) :=
  ∀ ops : Calls Cell, Get ops h i k (.object i) h.nodes.length (.normal (.object j),h)

inductive Finished (h : Memory) : Option Fault → Prepared Cell → Memory → Prop where
  | closed (ctor : Read t e (key "constructor") rangeId)
      (valid : t.extra.invalid = false ∧ t.extra.closed = h.extra.closed + 1) :
      Finished h (some .rangeError) (.throwValue (.object e),t) t
  | created (valid : t.extra.invalid = false ∧ t.extra.closed = h.extra.closed)
      (allocated : t.allocate {prototype := some helperProto} = (j,z))
      (fresh : t.node j = none) (installed : z.node j = some {prototype := some helperProto}) :
      Finished h none (.normal pair,t) z

theorem finished {h e out z} (ok : finish h e out = some z) : Finished h e out z := by
  obtain ⟨status,t⟩ := out
  cases e with
  | none =>
    cases status with
    | normal =>
      obtain ⟨_,guardedOk,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .created (of_decide_eq_true (guarded guardedOk)) rfl
        (t.allocate_fresh {prototype := some helperProto}) (t.node_allocate _)
    | _ => cases ok
  | some fault =>
    cases fault with
    | typeError => cases status <;> cases ok
    | rangeError =>
      cases status with
      | throwValue value =>
        cases value with
        | object i =>
          obtain ⟨_,ctor,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
          cases ok
          exact .closed (static_get (of_decide_eq_true (guarded ctor))) (of_decide_eq_true (guarded valid))
        | _ => cases ok
      | _ => cases ok

def Tested (p : Powers) (m : Mode) (i : ObjectId) (h : Memory) (q : Trial) (z : Memory) :=
  Read h i (key m.method.name) m.method.id ∧
  ∃ n out, q.size.eval p = some n ∧ Started (context i) h (m.request n) (.object i) out ∧
    Finished h q.expected out z

theorem tested {p m i h q z} (ok : trial p m i h q = some z) : Tested p m i h q z := by
  unfold trial at ok
  obtain ⟨_,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨n,ev,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,started,ok⟩ := Assign.bind_some_iff.mp ok
  exact ⟨static_get (of_decide_eq_true (guarded found)),n,out,ev,start_iff.mp started,finished ok⟩

inductive Tests (p : Powers) (m : Mode) (i : ObjectId) : Memory → List Trial → Memory → Prop where
  | nil : Tests p m i h [] h
  | cons (one : Tested p m i h q t) (rest : Tests p m i t qs z) : Tests p m i h (q::qs) z

theorem ran {p m i h qs z} (ok : run p m i h qs = some z) : Tests p m i h qs z := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨_,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (tested first) (ih tail)

def closes : List Trial → Nat
  | [] => 0
  | q::qs => q.expected.toList.length + closes qs

theorem one_close {h expect out t} (last : Finished h expect out t) :
    t.extra.closed = h.extra.closed + expect.toList.length := by
  cases last with
  | closed _ valid => exact valid.2
  | created valid allocated =>
    cases allocated
    exact valid.2

theorem closed_count {p m i h qs z} (done : Tests p m i h qs z) :
    z.extra.closed = h.extra.closed + closes qs := by
  induction done with
  | nil => rfl
  | @cons h q t qs z one _ ih =>
    obtain ⟨_,_,_,_,_,last⟩ := one
    rw [closes,← Nat.add_assoc,ih,one_close last]

def Verified (s : Program) :=
  Inputs 2 32 ∧ Inputs 2 53 ∧
  ∀ e : Engine, Exact e → ∃ i h z,
    Ready i h ∧ Tests (values e) s.method i h s.trials z ∧ z.extra.closed = closes s.trials

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨inputs.1,inputs.2,?_⟩
  intro e power
  rw [(measured e).mpr power]
  cases done : execute target p with
  | none => rw [check,done] at ok; cases ok
  | some z =>
    unfold execute at done
    obtain ⟨⟨i,h⟩,setup,rest⟩ := Assign.bind_some_iff.mp done
    refine ⟨i,h,z,ready setup,ran rest,?_⟩
    obtain ⟨_,_,eq⟩ := ready setup
    rw [closed_count (ran rest),eq]
    exact Nat.zero_add _

end JsProof.Test262.IteratorProposalExponent
