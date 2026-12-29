import Test262JSONTrapCall

/-! The result requires an actual injected reference still in the
root, a completed callback before the fault, and the precise site
and class of the abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONTrap
open Objects
open GeneratorMeta (V Store)

def countOK (wanted : Option Nat) (s : State) :=
  match wanted with
  | none => true
  | some n => decide (s.extra.returns.length = n) && decide (n < 9007199254740992)

def committed (p : Program) (input : Store) (i : ObjectId) (s : State) :=
  let index := Assign.indexKey p.slot
  s.extra.writes.contains i && !s.extra.returns.isEmpty &&
    (input.node i).any fun before =>
      (before.own index).isSome &&
      (s.node i).any fun after => decide (after.own index = some (.fresh (.object proxyId)))

def reports (p : Program) (s : State) : Objects.Completion V → Bool
  | .throwValue (.object e) =>
    decide (p.expected = .user) && decide (e+1 = s.nodes.length)
  | .typeError => decide (p.expected = .typeError) && decide (p.trap = .revoked)
  | _ => false

def result (p : Program) (root : V) (input : Store) (out : Outcome Log V) :=
  match root with
  | .object i =>
    decide (out.2.extra.failed = some p.trap) && reports p out.2 out.1 &&
      countOK p.count out.2 && committed p input i out.2
  | _ => false

inductive Raised (p : Program) (s : State) : Objects.Completion V → Prop where
  | error (expects : p.expected = .user) (fresh : e+1 = s.nodes.length) :
      Raised p s (.throwValue (.object e))
  | revoked (expects : p.expected = .typeError) (dead : p.trap = .revoked) :
      Raised p s .typeError

theorem raised {p s c} (ok : reports p s c = true) : Raised p s c := by
  cases c with
  | normal => cases ok
  | typeError =>
    obtain ⟨expects,reason⟩ := Bool.and_eq_true_iff.mp ok
    exact .revoked (of_decide_eq_true expects) (of_decide_eq_true reason)
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object e =>
      obtain ⟨expects,fresh⟩ := Bool.and_eq_true_iff.mp ok
      exact .error (of_decide_eq_true expects) (of_decide_eq_true fresh)

inductive Observed (p : Program) : V → Store → Outcome Log V → Prop where
  | stopped {s : State} {input : Store} (cause : s.extra.failed = some p.trap)
      (thrown : Raised p s c) (count : ∀ n, p.count = some n → s.extra.returns.length = n)
      (returned : s.extra.returns.isEmpty = false) (wrote : s.extra.writes.contains i = true)
      (start : input.node i = some before) (slot : (before.own (Assign.indexKey p.slot)).isSome = true)
      (finalNode : s.node i = some after)
      (post : after.own (Assign.indexKey p.slot) = some (.fresh (.object proxyId))) :
      Observed p (.object i) input (c,s)

theorem observed {p v h out} (ok : result p v h out = true) : Observed p v h out := by
  obtain ⟨c,s⟩ := out
  cases v with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨first,state⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨failure,size⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨site,msg⟩ := Bool.and_eq_true_iff.mp failure
    have count : ∀ n, p.count = some n → s.extra.returns.length = n := by
      intro n expected
      change countOK p.count s = true at size
      rw [expected,countOK] at size
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp size).1
    obtain ⟨steps,heap⟩ := Bool.and_eq_true_iff.mp state
    obtain ⟨writes,returns⟩ := Bool.and_eq_true_iff.mp steps
    have someCalls : s.extra.returns.isEmpty = false := by
      change (!s.extra.returns.isEmpty) = true at returns
      cases flag : s.extra.returns.isEmpty with
      | false => rfl
      | true => rw [flag] at returns; cases returns
    cases pre : h.node i with
    | none => rw [pre] at heap; cases heap
    | some before =>
      rw [pre] at heap
      obtain ⟨slot,finalHeap⟩ := Bool.and_eq_true_iff.mp heap
      cases post : s.node i with
      | none => rw [post] at finalHeap; cases finalHeap
      | some after =>
        rw [post] at finalHeap
        exact .stopped (of_decide_eq_true site) (raised msg) count
          someCalls writes pre slot post (of_decide_eq_true finalHeap)

def check (p : Program) : Bool :=
  p.target.build.any fun target =>
    JSONLive.run (realm p.trap target) p.source {} (world p) (result p)

def Verified (p : Program) :=
  ∃ target, p.target.build = some target ∧
    JSONLive.Execution (realm p.trap target) p.source {} (world p) (Observed p)

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases build : p.target.build with
  | none => rw [build] at ok; cases ok
  | some target =>
    rw [build] at ok
    exact ⟨target,build,JSONLive.execution (independent p) observed ok⟩

end JsProof.Test262.JSONTrap
