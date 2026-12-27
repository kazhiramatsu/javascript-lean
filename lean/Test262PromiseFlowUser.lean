import Test262PromiseFlowOrder

/-!
Custom constructors use ordinary receivers and two no-op callbacks. Static combinator calls access resolve, even on empty input. A poisoned Symbol.species getter would throw if accessed. Only the object returned by the chosen resolve method receives then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
def capability : PromiseExecutor.Body := [.invoke (.both .callback .callback)]

theorem provided : PromiseExecutor.Evaluate {} capability (PromiseExecutor.runBody {} capability) ∧
    (PromiseExecutor.runBody {} capability).state.cells = ⟨.callback,.callback⟩ ∧
    (PromiseExecutor.runBody {} capability).error = none :=
  ⟨PromiseExecutor.runBody_evaluates _ _,rfl,rfl⟩

inductive Resolver where
  | replace (useReplacement : Bool)
  | noop
  | throws

inductive Property where
  | resolve | species

def access (action : Resolver) : Property → Except Cause Resolver × Trace
  | .resolve => (.ok action,[.getResolve])
  | .species => (.error .testError,[.getSpecies])

inductive Output where
  | reference (replacement : Bool)
  | undef

def Resolver.call : Resolver → Except Cause Output
  | .replace side => .ok (.reference side)
  | .noop => .ok .undef
  | .throws => .error .testError

def empty : Comb → Trace
  | .race => []
  | .any => [.poison .aggregate,.capabilityReject .aggregate]
  | _ => [.capabilityResolve]

def rejectOpen (e : Cause) : Trace :=
  [.poison e] ++ (close false .missing (.thrown e)).2 ++ [.capabilityReject e]

def single (action : Resolver) : Trace :=
  [.value,.resolve 0] ++
    match action.call with
    | .error e => rejectOpen e
    | .ok .undef => [.getThen 0] ++ rejectOpen .typeError
    | .ok (.reference replacement) =>
      [.getThen 0,.thenCall 0,.write (if replacement then .replacement else .old),.step,.done]

def consume (op : Comb) (action : Resolver) (nonempty : Bool) : Report :=
  let (method,effects) := access action .resolve
  let finish :=
    match method with
    | .error e => [.capabilityReject e]
    | .ok selected =>
      [.acquire,.step,.done] ++ (if nonempty then single selected else empty op)
  {trace := [.construct] ++ effects ++ finish ++ [.returned]}

def poisoned (op : Comb) (calls raises : Bool) :=
  consume op (if raises then .throws else .noop) calls

theorem never_species (op : Comb) (action : Resolver) (nonempty : Bool) :
    species (consume op action nonempty).trace = false ∧
    access action .species = (.error .testError,[.getSpecies]) := by
  cases op <;> cases nonempty <;> cases action <;> exact ⟨rfl,rfl⟩

theorem selection (op : Comb) (side : Bool) :
    let report := consume op (.replace side) true
    writes .old report.trace = (if side then 0 else 1) ∧
    writes .replacement report.trace = (if side then 1 else 0) ∧
    report.world.queue = [] ∧ report.world.unhandled = [] := by
  cases side <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem poisoned_any :
    (poisoned .any true true).trace =
      [.construct,.getResolve,.acquire,.step,.done,.value,.resolve 0,.poison .testError,
       .getReturn,.capabilityReject .testError,.returned] := rfl

theorem custom_close (e : Cause) :
    rejectOpen e = [.poison e,.getReturn,.capabilityReject e] ∧
    (close false .missing (.thrown e)).1 = .thrown e := ⟨rfl,rfl⟩

end JsProof.Test262.PromiseFlow
