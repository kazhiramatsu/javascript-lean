import Test262ModuleTreeOutcome

/-!
The dependency list, static link, sibling traversal, queue derivation
and terminal observations are bound to all of the original sources.
Only the evaluator has a job limit. The semantic relation determines
a unique terminal state independently of that limit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open Objects

abbrev context (root : Source) (others : Graph) : Context :=
  ⟨database (root :: others),root⟩

def prepared (g ordered : Graph) : World :=
  {initial g with pending := ordered.map Source.name}

structure Success (root : Source) (others : Graph) (last : World) : Prop where
  asynchronous : (root :: others).any Source.hasTLA = true
  linked : Modules.Links (database (root :: others)) root.name .ready
  execution : ∃ ordered first,
    arrange root others = some ordered ∧
    Launches (context root others) (prepared (root :: others) ordered) ordered first ∧
    Drives (context root others) first last
  outcome : Accepted (root :: others) last

theorem evaluated {r g last} (ok : evaluate r g = some last)
    (valid : accepted (r :: g) last = true) : Success r g last := by
  unfold evaluate at ok
  obtain ⟨_,has,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨status,link,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | ready =>
    obtain ⟨order,sorted,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨first,start,jobs⟩ := Assign.bind_some_iff.mp ok
    exact ⟨allowed has,Modules.link_sound link,
      ⟨order,first,sorted,launched start,driven jobs⟩,accepted_ok valid⟩
  | _ => contradiction

theorem Success.unique {root g a b} (x : Success root g a) (y : Success root g b) :
    a = b := by
  obtain ⟨us,p,sorted,initial,run⟩ := x.execution
  obtain ⟨vs,q,order,first,steps⟩ := y.execution
  cases Option.some.inj (sorted.symm.trans order)
  cases Option.some.inj (initial.result.symm.trans first.result)
  exact run.unique steps

def Pass (input : List Modules.File) : Prop :=
  ∃ root others last, Reads input (root :: others) ∧ Success root others last

theorem sound {input} (ok : check input = true) : Pass input := by
  unfold check at ok
  cases parse : Read.files input with
  | none => rw [parse] at ok; contradiction
  | some units =>
    cases units with
    | nil => rw [parse] at ok; contradiction
    | cons root g =>
      rw [parse] at ok
      change (evaluate root g).any (accepted (root :: g)) = true at ok
      cases res : evaluate root g with
      | none => rw [res] at ok; contradiction
      | some last =>
        rw [res] at ok
        exact ⟨root,g,last,reads parse,evaluated res ok⟩

end JsProof.Test262.ModuleTree
