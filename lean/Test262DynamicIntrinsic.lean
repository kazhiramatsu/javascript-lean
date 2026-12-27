import Test262DynamicIntrinsicRead

/-!
A single literal import on a modified global object, with both Script modes and a closed passive dependency. The namespace represented by object 0 in the task projection is supplied by the linked module cache. The promise object belongs to the separate ordinary heap projection. No later reaction or unhandled rejection is permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIntrinsic
open DynamicActive (Request prepare resolved deliver settledOne)
open DynamicReuse (Cache Loaded load loaded)
open Modules (File)

def check : List File → Bool
  | [root,dep] => match readSource false root.source with
    | none => false
    | some p => decide (Modules.Parse.ascii p.path = some dep.name) &&
        (load .script root.name dep).isSome
  | _ => false

structure Completed (strict : Bool) (root dep : File) (p : Program) (m : Cache) : Prop where
  parsed : readSource strict root.source = some p
  changed : Replaced
  intrinsic : evaluate p = some (4,16,0,pending p,issued)
  waiting : (pending p).tasks.lookup 0 = some (.pending [])
  requests : (pending p).requests = [⟨0,.literal p.path,p.path,[]⟩]
  assertions : Observed
  normal : script p = some (.undef,pending p,issued)
  path : Modules.Parse.ascii p.path = some dep.name
  graph : Loaded .script root.name dep m
  replies : prepare (.file dep.name) (pending p).requests = some [resolved]
  settled : deliver (pending p).tasks [resolved] = some (settledOne resolved)
  fulfilled : (settledOne resolved).lookup 0 = some (.settled (.fulfilled (.object 0)))
  quiet : (settledOne resolved).queue = [] ∧ (settledOne resolved).unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧ Completed strict root dep p m

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [check] at ok
    cases read : readSource false root.source with
    | none => rw [read] at ok; cases ok
    | some p =>
      rw [read] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      have same := of_decide_eq_true ok.1
      cases cached : load .script root.name dep with
      | none =>
        have ready := ok.2
        rw [cached] at ready
        cases ready
      | some m =>
        obtain ⟨finish,fulfilled⟩ := DynamicActive.one p.path tail resolved rfl
        exact ⟨root,dep,p,m,rfl,both read strict,replaced,(intrinsic p).1,(intrinsic p).2.1,
          rfl,observed,succeeds p,same,loaded cached,DynamicActive.prepared same tail,
          finish.settled,fulfilled,finish.quiet,rfl⟩

theorem Completed.separated {strict root dep p m} (h : Completed strict root dep p m) :
    invokeGlobal p = some (.throwValue (.primitive (.text p.body)),swapped) ∧
    script p = some (.undef,pending p,issued) ∧
    objectRead issued 11 "Promise" = some 15 ∧
    objectRead issued 16 "constructor" = some 4 ∧
    (∀ method, Inherited method) :=
  ⟨wrong_target p,h.normal,rfl,rfl,h.assertions.methods⟩

theorem Completed.clean {strict root dep p m} (h : Completed strict root dep p m) :
    ∃ rs tasks, prepare (.file dep.name) (pending p).requests = some rs ∧
      deliver (pending p).tasks rs = some tasks ∧
      tasks.lookup 0 = some (.settled (.fulfilled (.object 0))) ∧
      tasks.unhandled = [] ∧ tasks.queue = [] ∧
      ModuleLive.get m.slots ⟨dep.name,ModuleLive.namespaceKey⟩ =
        some (.value (.space dep.name)) :=
  ⟨_,_,h.replies,h.settled,h.fulfilled,h.quiet.2,h.quiet.1,h.graph.dynamic⟩

end JsProof.Test262.DynamicIntrinsic
