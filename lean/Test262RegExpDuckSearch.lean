import Test262RegExpDuckSearchRead
import Test262RegExpDuckSearchContrast
import Test262IteratorFragments

/-! Fragments bind every byte and the replay checks each scenario
separately. No expected result supplies an execution witness. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
namespace JsProof.Test262.RegExpDuckSearch

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  items : List Item
  same : tree.items = items
  program : Program
  assembled : produced items = some program

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.program = true

theorem one (m : Scenario) (r : Row)
    (a : accepts false .basic r = true) (b : accepts true .basic r = true)
    (c : accepts false m r = true) (d : accepts true m r = true)
    (e : accepts false .poison r = true) : probes m r = true := by
  rw [probes,a,b,c,d,e]
  rfl

theorem empty (m : Scenario) : ([] : List Row).all (probes m) = true := rfl

theorem step (m : Scenario) (r : Row) (rs : List Row)
    (head : probes m r = true) (tail : rs.all (probes m) = true) :
    (r :: rs).all (probes m) = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

theorem both (p : Program) (a : p.first.all (probes .fixed) = true)
    (b : p.second.all (probes .guarded) = true) : check p = true :=
  Bool.and_eq_true_iff.mpr ⟨a,b⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body items p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true items body ∧ produced items = some p ∧
    (∃ tail, RegExpDuck.Headed view (RegExpDuck.declaration false) (compact items) tail ∧
      bodyPlan tail = some p) ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.items,snapshot.program,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,snapshot.assembled,class_body snapshot.assembled,verified done⟩

end JsProof.Test262.RegExpDuckSearch
