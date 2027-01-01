import FlowModuleTreeTurn
import Test262ModuleTree

/-! Start the synchronous prefixes of all direct dependencies in order.
Then run the shared queue, including root work, to its unique terminal
state. The finite witness for the driver counts the final idle check. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)

open Flow.Linear.Until (loop Path Cut)
open Flow (Runs)

def launch (ctx : Context) : Graph → Command
  | [] => .done ()
  | src :: rest => .read fun s =>
      if s.failed then .done () else (start ctx src).bind fun _ => launch ctx rest

theorem launch_eq (ctx : Context) (us : Graph) (s : World) :
    store (launch ctx us) s = ModuleTree.launch ctx s us := by
  induction us generalizing s with
  | nil => rfl
  | cons src rest ih =>
    rw [launch,store_read,ModuleTree.launch]
    cases s.failed with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),store_then,start_eq]
      cases ModuleTree.start ctx s src with
      | none => rfl
      | some t => exact ih t

variable {ctx : Context} {s t : World} {us : Graph}

def program (ctx : Context) (us : Graph) (fuel : Nat) : Command :=
  (launch ctx us).bind fun _ => loop (turn ctx) fuel

def Run (ctx : Context) (us : Graph) (s t : World) : Prop :=
  ∃ fuel, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program ctx us fuel) s)
    (Flow.VM.start (.done ()) t)

theorem launch_iff :
    Runs Flow.Linear.machine (launch ctx us) s () t ↔ ModuleTree.Launches ctx s us t := by
  rw [Flow.Linear.store_iff,launch_eq]
  exact ⟨ModuleTree.launched,ModuleTree.Launches.result⟩

theorem split_run :
    Run ctx us s t ↔ ∃ u, Runs Flow.Linear.machine (launch ctx us) s () u ∧ Drive ctx u t := by
  constructor
  · rintro ⟨n,h⟩
    rw [Flow.VM.execution_iff,program,Runs.bind_iff] at h
    obtain ⟨⟨⟩,u,start,rest⟩ := h
    exact ⟨u,start,n,Flow.VM.execution_iff.mpr rest⟩
  · rintro ⟨u,start,n,rest⟩
    exact ⟨n,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨(),u,start,Flow.VM.execution_iff.mp rest⟩)⟩

theorem run_iff :
    Run ctx us s t ↔ ∃ u, ModuleTree.Launches ctx s us u ∧ ModuleTree.Drives ctx u t := by
  rw [split_run]
  constructor
  · rintro ⟨u,a,b⟩; exact ⟨u,launch_iff.mp a,drive_iff.mp b⟩
  · rintro ⟨u,a,b⟩; exact ⟨u,launch_iff.mpr a,drive_iff.mpr b⟩

theorem Run.cuts (h : Run ctx us s t) :
    ∃ u n, Runs Flow.Linear.machine (launch ctx us) s () u ∧
      (∀ fuel, effect (loop (turn ctx) fuel) u = some ((),t) ↔ n ≤ fuel) ∧
      ∀ k, k < n → ∃ v, Cut (turn ctx) u k v ∧ Path (turn ctx) v (n-k) () t := by
  obtain ⟨u,start,drive⟩ := split_run.mp h
  obtain ⟨n,path⟩ := Flow.Linear.Until.trace_iff.mp drive
  exact ⟨u,n,start,path.cost,fun _ lt => path.split lt⟩

structure Trace (root : Source) (others : Graph) (last : World) : Prop where
  asynchronous : (root :: others).any Source.hasTLA = true
  linked : Modules.Links (ModuleTree.database (root :: others)) root.name .ready
  body : ∃ ordered, ModuleTree.arrange root others = some ordered ∧
    Run (ModuleTree.context root others) ordered (ModuleTree.prepared (root :: others) ordered) last
  observed : ModuleTree.Accepted (root :: others) last

theorem trace_iff {r : Source} {g : Graph} : Trace r g t ↔ ModuleTree.Success r g t := by
  constructor
  · rintro ⟨a,b,⟨order,sorted,h⟩,c⟩
    obtain ⟨u,first,drive⟩ := run_iff.mp h
    exact ⟨a,b,⟨order,u,sorted,first,drive⟩,c⟩
  · rintro ⟨a,b,⟨order,u,sorted,first,drive⟩,c⟩
    exact ⟨a,b,⟨order,sorted,run_iff.mpr ⟨u,first,drive⟩⟩,c⟩

theorem Trace.unique {r : Source} {g : Graph} (x : Trace r g s) (y : Trace r g t) : s = t :=
  (trace_iff.mp x).unique (trace_iff.mp y)

def Pass (input : List Modules.File) : Prop :=
  ∃ root others last, ModuleTree.Reads input (root :: others) ∧ Trace root others last

theorem pass_iff {input : List Modules.File} : Pass input ↔ ModuleTree.Pass input := by
  constructor
  · rintro ⟨r,g,last,files,h⟩; exact ⟨r,g,last,files,trace_iff.mp h⟩
  · rintro ⟨r,g,last,files,h⟩; exact ⟨r,g,last,files,trace_iff.mpr h⟩

theorem sound {input : List Modules.File} (ok : ModuleTree.check input = true) : Pass input :=
  pass_iff.mpr (ModuleTree.sound ok)

end JsProof.Test262.ModuleTreeComposition
