import Test262DatePeerCopyRealm

/-! Every new instance allocated by the outer expression is local.
DateCopy.select quantifies over arbitrary fallbacks. FreshCopy also
establishes the corresponding concrete conversion steps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.DatePeerCopy
open Objects Dates
open Dates.FreshCopy (stamp make pair Copied)
open GeneratorMeta (key V)

structure Case where
  input : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Phase where
  once : Case
  body : Nat
  twice : Case
  deriving Lean.ToExpr

structure Program where
  home : Phase
  peer : Phase
  deriving Lean.ToExpr

def Case.epoch (r : Case) := stamp r.input
def Case.ok (r : Case) := decide (r.input ≤ 8640000000000000 ∧ r.input = r.expected)

def step (w : Store) (s : Origin) (r : Case) :=
  pair w s.proto Origin.home.proto r.epoch
def inner (w : Store) (s : Origin) (r : Case) := make w s.proto r.epoch
def between (w : Store) (s : Origin) (p : Phase) := step (poisoned w s) s p.once
def after (w : Store) (s : Origin) (p : Phase) :=
  step (patched (between w s p) s) s p.twice

structure Loaded (w : Store) (s : Origin) : Prop where
  origin : bound w s
  home : bound w .home
  getter : ∃ proto, w.heap.node Origin.home.proto = some proto ∧
    proto.own (key "getTime") = some (descriptor (.object Origin.home.time))

structure Observed (w : Store) (s : Origin) (r : Case) : Prop where
  ready : Loaded w s
  init : Construct (.millis r.input) r.epoch
  clipped : TimeClip.run (.ofInt r.input) = r.epoch
  slot : Copied w s.proto Origin.home.proto r.epoch
  anyFallback : ∀ other, DateCopy.select other (.object w.heap.nodes.length) (inner w s r)
    = some (.normal r.epoch,inner w s r)
  method : ∀ call, Get call (step w s r).heap (inner w s r).heap.nodes.length
    (key "getTime") (.object (inner w s r).heap.nodes.length) 2
    (.normal (.object Origin.home.time),(step w s r).heap)
  same : Values.Number.sameValue (.ofInt r.input) (.ofInt r.expected) = true

theorem observed {w s r} (live : Loaded w s) (ok : r.ok = true) : Observed w s r := by
  have bounds : r.input ≤ 8640000000000000 ∧ r.input = r.expected :=
    of_decide_eq_true ok
  have valid : r.epoch.Valid :=
    ⟨Int.le_trans (by decide : -limit ≤ 0) (Int.natCast_nonneg _),Int.ofNat_le.mpr bounds.1⟩
  have exactTime : Dates.exact r.input = true :=
    decide_eq_true ⟨Int.le_trans (by decide) (Int.natCast_nonneg r.input),
      Int.le_trans (show (r.input : Int) ≤ limit from Int.ofNat_le.mpr bounds.1) (by decide)⟩
  have makeTime := Construct.millis exactTime
  have eq : Epoch.clip r.input = r.epoch := ite_eq_left valid
  rw [eq] at makeTime
  have got := FreshCopy.copied w s.proto Origin.home.proto valid
  refine ⟨live,makeTime,TimeClip.exact valid,got,?_,?_,
    (Values.Number.sameValue_iff _ _).mpr (by rw [bounds.2])⟩
  · have slot := (w.pushed {prototype:=some s.proto} (some r.epoch)).2.2.1
    apply DateCopy.bypass_iff.mpr
    refine ⟨w.heap.nodes.length,r.epoch,?_,DateCopy.stable valid⟩
    rw [World.slot,inner,make,slot]
    rfl
  · intro call
    obtain ⟨proto,node,keyFound⟩ := live.getter
    have parent := (got.kept.2 _ _ node).1
    exact ⟨_,Search.parent got.outer rfl rfl (Search.own parent keyFound),.data⟩

def Phase.ok (p : Phase) :=
  p.once.ok && decide (p.body ≤ 9007199254740991) && p.twice.ok

def check (p : Program) := p.home.ok && p.peer.ok

structure History (w : Store) (s : Origin) (p : Phase) : Prop where
  clear : Writes w s
  before : Observed (poisoned w s) s p.once
  assign : Override (between w s p) s
  later : Observed (patched (between w s p) s) s p.twice

end JsProof.Test262.DatePeerCopy
