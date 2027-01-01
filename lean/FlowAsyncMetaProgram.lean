import FlowAsyncMetaLoop

/-!
Check authority before execution. Each command passes the restricted
async syntax check, excluding synchronous resumptions. Save the command
post-state separately from the later allocations for the receiver loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Command Event)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMetaComposition (Code driver driver_iff)
open AsyncMeta (Policy Input ObservedLoop)

def safe : List Command → Code Unit
  | [] => .done ()
  | c :: cs => .read fun _ => insist (AsyncMeta.safe c) (safe cs)

theorem guarded {A : Type} {ok : Bool} {x : Code A} {h t : World} {a : A} :
    Runs machine (insist ok x) h a t ↔ ok = true ∧ Runs machine x h a t := by
  cases ok with
  | true => exact ⟨fun r => ⟨rfl,r⟩,fun r => r.2⟩
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1

theorem safe_iff {cs : List Command} {s t : World} :
    Runs machine (safe cs) s () t ↔ (∀ c ∈ cs, AsyncMeta.safe c = true) ∧ t = s := by
  rw [← Values.checked_all]
  induction cs with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons c cs ih =>
    rw [safe,Runs.read_iff,guarded,ih,List.all_cons,Bool.and_eq_true,and_assoc]

structure Receipt where
  events : List Event
  before : World
  receivers : List V

def finish (es : List Event) (xs : Option (List Input)) : Code Receipt :=
  .read fun h => (loop xs).bind fun vs => .done ⟨es,h,vs⟩

def run (policy : Policy) (p : AsyncMeta.Program) : Code Receipt :=
  insist (decide (p.policy = policy)) <| insist p.observes <|
  (safe p.commands).bind fun _ =>
    (driver p.commands).bind fun es => finish es p.loop

theorem finish_iff {es : List Event} {xs : Option (List Input)} {s t : World} {r : Receipt} :
    Runs machine (finish es xs) s r t ↔
      r.events = es ∧ r.before = s ∧ ObservedLoop s xs ∧
        AsyncMeta.inputs s (xs.getD []) = (r.receivers,t) := by
  rw [finish,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨vs,t,ran,last⟩
    cases last
    exact ⟨rfl,rfl,loop_iff.mp ran⟩
  · obtain ⟨events,h,vs⟩ := r
    change events = es ∧ h = s ∧ _ → _
    rintro ⟨rfl,rfl,proof⟩
    exact ⟨_,_,loop_iff.mpr proof,.done⟩

theorem run_iff {policy : Policy} {p : AsyncMeta.Program} {s t : World} {r : Receipt} :
    Runs machine (run policy p) s r t ↔
      p.policy = policy ∧ p.observes = true ∧ (∀ c ∈ p.commands, AsyncMeta.safe c = true) ∧
      GeneratorMeta.Ran s p.commands (r.events,r.before) ∧ ObservedLoop r.before p.loop ∧
      AsyncMeta.inputs r.before (p.loop.getD []) = (r.receivers,t) := by
  rw [run,guarded,guarded,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨auth,obs,⟨⟩,u,ok,body⟩
    obtain ⟨valid,rfl⟩ := safe_iff.mp ok
    obtain ⟨es,h,commands,tail⟩ := Runs.bind_iff.mp body
    obtain ⟨rfl,rfl,proof⟩ := finish_iff.mp tail
    exact ⟨auth,obs,valid,driver_iff.mp commands,proof⟩
  · rintro ⟨auth,obs,valid,ran,proof⟩
    exact ⟨auth,obs,(),s,safe_iff.mpr ⟨valid,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,driver_iff.mpr ran,finish_iff.mpr ⟨rfl,rfl,proof⟩⟩⟩

end JsProof.Test262.AsyncMetaComposition
