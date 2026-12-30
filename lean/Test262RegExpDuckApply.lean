import Test262RegExpDuckApplyRead
import Test262IteratorFragments

/-! Fragments bind every byte and the replay checks each scenario
separately. No expected result supplies an execution witness. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
namespace JsProof.Test262.RegExpDuckApply

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk line true body
  items : List Item
  same : tree.items = items
  program : Program
  assembled : produced items = some program

structure Certificate (body : String) where
  syntaxTree : Snapshot body
  checked : check syntaxTree.program = true

open RegExpExecMatrix (Row)

theorem one (e : Effect) (m : Method) (d : Bool) (r : Row)
    (a : accepts m d .basic r = true)
    (b : accepts m d .fixed r = true)
    (c : accepts m d (.changing e) r = true) : triple e m d r = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩

theorem empty (e : Effect) : ([] : List Row).all (probes e) = true := rfl

theorem step (e : Effect) (r : Row) (rs : List Row)
    (a : triple e .matching false r = true) (b : triple e .matching true r = true)
    (c : triple e .replacing false r = true) (d : triple e .replacing true r = true)
    (tail : rs.all (probes e) = true) : (r :: rs).all (probes e) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,tail⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩,d⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ head body items p, effective = script strict (head ++ body) ∧ headerOK head = true ∧
    IteratorFragments.Spells line true items body ∧ produced items = some p ∧
    (∃ tail, RegExpDuck.Headed view (RegExpDuck.declaration true) (compact items) tail ∧
      bodyPlan tail = some p) ∧ Verified p

theorem pass {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (done : check snapshot.program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,snapshot.items,snapshot.program,congrArg (script strict) bind,comment,
    snapshot.same ▸ snapshot.tree.source,snapshot.assembled,class_body snapshot.assembled,verified done⟩

end JsProof.Test262.RegExpDuckApply
