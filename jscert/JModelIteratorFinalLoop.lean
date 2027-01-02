import JModelIteratorFinalAction

/-!
Every block visits every factory. Each factory test has its own final state, while both loops retain the shared class and methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
variable {bs : List Block} {ms : List Apply}
open IteratorRelease (Executions Loops loop loops)

def Attempt (fixed : Bool) (spec : Spec) (c : ObjectId) (b : Block) (h : Memory) (a : Apply) :=
  ∃ z, Action fixed spec c h b a z

def Group (fixed : Bool) (p : IteratorRelease.Program) (c : ObjectId) (h : Memory) (b : Block) :=
  Series.Inspect (Attempt fixed p.spec c b) h p.actions

theorem loop_iff :
    Executions spec c h b ms ↔ Series.Inspect (Attempt false spec c b) h ms := by
  induction ms with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons a rest ih =>
    rw [Series.inspect_cons,← ih]
    constructor
    · intro path
      cases path with
      | cons first tail => exact ⟨⟨_,action_iff.mpr first⟩,tail⟩
    · exact fun ⟨⟨_,first⟩,tail⟩ => .cons (action_iff.mp first) tail

theorem loops_iff :
    Loops p c h bs ↔ Series.Inspect (Group false p c) h bs := by
  induction bs with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons b rest ih =>
    rw [Series.inspect_cons,← ih]
    constructor
    · intro path
      cases path with
      | cons first tail => exact ⟨loop_iff.mp first,tail⟩
    · exact fun ⟨first,tail⟩ => .cons (loop_iff.mpr first) tail

theorem loop_checked :
    Series.Inspect (Attempt true spec c b) h ms ↔ loop spec c h b ms = true := by
  induction ms with
  | nil => exact ⟨fun _ => rfl,fun _ => Series.inspect_empty⟩
  | cons a rest ih =>
    rw [Series.inspect_cons,loop,Bool.and_eq_true_iff,ih]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨_,ok⟩
      rw [action_checked.mp ok]
      rfl
    · intro accepted
      cases ran : Test262.IteratorRelease.run spec c h b a with
      | none => rw [ran] at accepted; cases accepted
      | some t => exact ⟨t,action_checked.mpr ran⟩

theorem loops_checked :
    Series.Inspect (Group true p c) h bs ↔ loops p c h bs = true := by
  induction bs with
  | nil => exact ⟨fun _ => rfl,fun _ => Series.inspect_empty⟩
  | cons b rest ih =>
    rw [Series.inspect_cons,loops,Bool.and_eq_true_iff]
    exact and_congr loop_checked ih

theorem all_actions (ran : Series.Inspect (Group fixed p c) h bs)
    (outer : b ∈ bs) (inner : a ∈ p.actions) :
    ∃ z, Action fixed p.spec c h b a z :=
  Series.inspect_each.mp (Series.inspect_each.mp ran b outer) a inner

theorem project_all (ran : Series.Inspect (Group true p c) h bs) :
    Series.Inspect (Group false p c) h bs := by
  refine Series.inspect_each.mpr fun b outer => Series.inspect_each.mpr fun a inner => ?_
  obtain ⟨z,ok⟩ := all_actions ran outer inner
  exact ⟨z,weaken ok⟩

end JsProof.JSCert.Registered.IteratorFinalizers
