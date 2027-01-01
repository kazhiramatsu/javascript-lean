import JSiteReachTree
import JSiteHeads

/-!
The current store, any store inside a pending reply or nested control,
and the result store (if there is one) all extend the same initial
domains. These statements make no claim that neighboring snapshots
inside the same continuation are ordered with respect to each other.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

inductive Carries : Bool → T → T → Prop where
  | terminal {s r} : Carries false (.node "out_ter" [s,r]) s
  | returned {s x} : Carries true (.node "specret_val" [s,x]) s
  | abrupt {s r} : Carries true (.node "specret_out" [.node "out_ter" [s,r]]) s

def Released : Judgment → T → Prop
  | .javascript _ o | .expr _ _ _ o | .stat _ _ _ o | .prog _ _ _ o => Carries false o.val
  | .spec _ _ _ o => Carries true o.val

inductive Snapshot (g : Judgment) : T → Prop where
  | entry : Snapshot g (initialState g)
  | saved {s y k i b} : Within (Routing.payload g) y →
      OutSelection.plan y.tag = some (k,i,b) → Carries b (y.atN i) s → Snapshot g s
  | answer {s} : Released g s → Snapshot g s

inductive Seen (cfg : Input) (g : Judgment) (s : T) : Prop where
  | node {q} : NoSymbols.Visit cfg g q → Snapshot q s → Seen cfg g s

variable {cfg : Input} {g q : Judgment} {base : Watch} {s x : T} {b : Bool}

theorem Carries.actual (h : Carries b x s) : x ≠ .fault "index" := by
  cases h <;> intro bad <;> cases bad

theorem Carries.kept (h : Carries b x s) (value : Payload base b x) : Retains base s := by
  cases h with
  | terminal => exact Outcome.retained value
  | returned => exact Reply.retained value
  | abrupt => exact Outcome.retained (Reply.thrown value rfl)

theorem Entry.current (h : Entry base g) : Retains base (initialState g) := by
  cases g with
  | javascript =>
    change base.root = initial at h
    change Retains base initial
    rw [← h]
    exact Retains.identity _
  | _ => exact h.1

theorem Entry.control (h : Entry base g) :
    ∀ y, Within (Routing.payload g) y → Direct base y := by
  cases g with
  | javascript =>
    intro y path
    have ok : Control base (atom "javascript") := clear (by change Index "javascript" none []; decide +kernel)
    exact (ok y path).1
  | _ => exact Admitted.direct h.2

theorem Return.kept (h : Return base g) (out : Released g s) : Retains base s := by
  cases g with
  | spec => exact Carries.kept (b:=true) out h
  | _ => exact Carries.kept (b:=false) out h

theorem Snapshot.kept (spot : Snapshot g s) (entry : Entry base g) (ret : Return base g) :
    Retains base s := by
  cases spot with
  | entry => exact entry.current
  | saved sub hit carry => exact carry.kept (entry.control _ sub _ _ _ hit carry.actual)
  | answer exit => exact ret.kept exit

theorem Seen.kept (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) : Retains (initialState g) s := by
  cases h with
  | node path spot =>
    have reached := (all_nodes table input path).2
    exact spot.kept reached.1 reached.2

theorem Seen.current (path : NoSymbols.Visit cfg g q) : Seen cfg g (initialState q) :=
  .node path .entry

theorem Seen.finished (run : Execution.Derives cfg g) (out : Released g s) :
    Seen cfg g s := .node (.root run) (.answer out)

theorem Seen.initial (run : Execution.Derives cfg g) : Seen cfg g (initialState g) :=
  Seen.current (.root run)

theorem Seen.saved {y : T} {k : String} {i : Nat}
    (path : NoSymbols.Visit cfg g q)
    (sub : Within (Routing.payload q) y)
    (hit : OutSelection.plan y.tag = some (k,i,b))
    (carry : Carries b (y.atN i) s) : Seen cfg g s :=
  .node path (.saved sub hit carry)

end JsProof.JSCert.Typed.Reach
