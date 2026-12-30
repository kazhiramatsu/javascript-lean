import Test262RegExpSplitTraceRead
import Test262IteratorFragments

/-! A balanced tree of locally checked productions binds every byte.
The assembled list feeds the monitored split executions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.RegExpSplitTrace
open Objects
open PrimitiveHome (key)
open Values (Datum Text)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  rows : Program
  same : tree.items = rows

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.rows = true

def project (t : RegExpTrace.World) (id : Nat) : Option Text := do
  let (.normal (some s),_) ← encode t id | none
  return s

theorem staged (c : Command) (h t : RegExpTrace.World) (s : Text)
    (before : beginRow c.data = some h)
    (during : split c.data h = some (.normal (.object h.nodes.length),t))
    (after : project t h.nodes.length = some s)
    (tested : matchesRow c ⟨s,t⟩ = true) : accepts c = true := by
  obtain ⟨⟨result,u⟩,wrote,text⟩ := Assign.bind_some_iff.mp after
  cases result with
  | normal x =>
    cases x with
    | some y =>
      cases text
      unfold accepts action
      rw [before]
      dsimp only [bind,Option.bind]
      rw [during]
      dsimp only
      rw [ite_eq_left rfl,wrote]
      exact tested
    | _ => cases text
  | _ => cases text

theorem stop : all [] = true := rfl

theorem advance (c : Command) (cs : List Command)
    (here : accepts c = true) (rest : all cs = true) : all (c::cs) = true :=
  Bool.and_eq_true_iff.mpr ⟨here,rest⟩

theorem checked_script (items : Program) (cs : List Command)
    (assembled : produced items = some cs) (ok : all cs = true) : check items = true := by
  rw [check,assembled]
  exact ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true p body ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.rows = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.rows,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,verified done⟩

end JsProof.Test262.RegExpSplitTrace
