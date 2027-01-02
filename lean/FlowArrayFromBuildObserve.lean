import FlowArrayFromBuildProbe

/-! Check the constructor arguments and identities on the actual end
heap. The helper branch returns the post-deletion heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open Flow.Linear.Query (eval)
open Values (Datum)

def report (h : Memory) (i : ObjectId) : IteratorBuild.Program → Code Unit Memory
  | .forward _ arity first =>
    (data h i (key "args")).bind fun
    | .object args =>
      (read h args lengthKey (.primitive arity)).bind fun _ =>
      (read h args (indexKey 0) (.primitive first)).bind fun _ =>
      (instanceOf h i Id.ctor).bind fun _ => .done h
    | _ => .blocked "missing arguments"
  | .custom _ _ count arity =>
    (instanceOf h i Id.ctor).bind fun _ =>
    (read h i (key "constructor") (.object Id.ctor)).bind fun _ =>
    insist (decide (Datum.number h.extra.count = count ∧ h.extra.thisVal = .object i)) <|
      fetch h.extra.args fun args =>
      (read h args lengthKey (.primitive arity)).bind fun _ => .done h
  | .emptyObject => (read h i (key "constructor") (.object Id.objectCtor)).bind fun _ => .done h
  | .fallback n =>
    (instanceOf h i Id.arrayCtor).bind fun _ =>
    (read h i lengthKey (.primitive n)).bind fun _ => .done h
  | .replace _ _ _ n =>
    (Flow.Linear.isolate h (probe i [48] (ArrayFrom.index n) (trial n))).bind fun result =>
      .done result.2

theorem report_eq (h : Memory) (i : ObjectId) (p : IteratorBuild.Program) :
    eval (report h i p) = observe h i p := by
  cases p with
  | forward =>
    rw [report,Flow.Linear.Query.bind,data_eq,observe]
    apply Flow.Linear.continue_eq
    intro v
    cases v with
    | object =>
      rw [Flow.Linear.Query.bind,read_eq]
      apply Flow.Linear.continue_eq
      intro
      rw [Flow.Linear.Query.bind,read_eq]
      apply Flow.Linear.continue_eq
      intro
      rw [Flow.Linear.Query.bind,instance_eq]
      rfl
    | _ => rfl
  | custom =>
    rw [report,Flow.Linear.Query.bind,instance_eq,observe]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.bind,read_eq]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.test]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.lookup]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.bind,read_eq]
    rfl
  | emptyObject => rw [report,Flow.Linear.Query.bind,read_eq,observe]; rfl
  | fallback =>
    rw [report,Flow.Linear.Query.bind,instance_eq,observe]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.bind,read_eq]
    rfl
  | replace _ _ _ n =>
    rw [report,Flow.Linear.Query.bind,Flow.Linear.Query.run,observe,← probe_store,Flow.Linear.store]
    cases effect (probe i [48] (ArrayFrom.index n) (trial n)) h <;> rfl

end JsProof.Test262.IteratorBuildComposition
