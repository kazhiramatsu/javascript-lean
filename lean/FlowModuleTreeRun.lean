import FlowModuleTreeStep

/-! Finishing a child releases one pending name. Finishing the root
settles the graph promise. A module with top-level await first settles
its own capability and defers the finish to the scheduled reaction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


def finish (ctx : Context) (x : String) : Command :=
  .read fun s =>
    insist (s.started.contains x && !(s.finished.contains x)) <|
      .write (ModuleTree.log {s with finished := x :: s.finished} (.finish x))
        (if x == ctx.root.name then settle 0 normal else
          insist (s.pending.contains x) <|
            Flow.Linear.modify fun t => {t with pending := s.pending.erase x})

def exit (ctx : Context) (src : Source) (cap : Option Nat) : Command :=
  .read fun s => .write (ModuleTree.log s (.exit src.name))
    (match cap with
     | some id => settle id normal
     | none => finish ctx src.name)

theorem finish_eq (ctx : Context) (x : String) (s : World) :
    store (finish ctx x) s = ModuleTree.finish ctx s x := by
  rw [finish,store_read,store_test,store_write,ModuleTree.finish]
  cases s.started.contains x && !(s.finished.contains x) with
  | false => rfl
  | true =>
    cases x == ctx.root.name with
    | false => rw [ite_eq_right (by decide : false ≠ true),store_test]; rfl
    | true =>
      rw [ite_eq_left (Eq.refl true),settle_eq]
      rfl

theorem exit_eq (ctx : Context) (src : Source) (cap : Option Nat) (s : World) :
    store (exit ctx src cap) s = ModuleTree.exit ctx s src cap := by
  cases cap with
  | none => exact finish_eq _ _ _
  | some => exact settle_eq _ _ _

def segment (ctx : Context) (src : Source) (cap : Option Nat) : List Instr → Command
  | [] => .read fun s => if s.failed then .done () else exit ctx src cap
  | op :: rest => .read fun s =>
    if s.failed then .done ()
    else perform ctx ⟨src,cap,rest⟩ (segment ctx src cap rest) op

theorem segment_eq (ctx : Context) (src : Source) (cap : Option Nat) (xs : List Instr) (s : World) :
    store (segment ctx src cap xs) s = ModuleTree.segment ctx src cap xs s := by
  induction xs generalizing s with
  | nil =>
    rw [segment,store_read,ModuleTree.segment]
    cases s.failed with
    | true => rfl
    | false => exact exit_eq _ _ _ _
  | cons x xs ih =>
    rw [segment,store_read,ModuleTree.segment]
    cases s.failed with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),perform_eq]
      cases ModuleTree.applyInstr ctx s ⟨src,cap,xs⟩ x with
      | none => rfl
      | some next =>
        cases next with
        | step t => exact ih t
        | paused => rfl

def start (ctx : Context) (src : Source) : Command :=
  .read fun s => insist (!s.started.contains src.name) <|
    .write (ModuleTree.log {s with started := src.name :: s.started} (.enter src.name))
      ((capability src).bind fun cap => segment ctx src cap src.body)

theorem start_eq (ctx : Context) (src : Source) (s : World) :
    store (start ctx src) s = ModuleTree.start ctx s src := by
  rw [start,store_read,store_test,store_write,store_bind,capability_eq,ModuleTree.start]
  dsimp only
  cases ModuleTree.capability (ModuleTree.log {s with started := src.name :: s.started} (.enter src.name)) src with
  | none => rfl
  | some p =>
    cases !s.started.contains src.name with
    | false => rfl
    | true => exact segment_eq _ _ _ _ _

theorem once {ctx : Context} {src : Source} {s t : World}
    (h : Flow.Runs Flow.Linear.machine (start ctx src) s () t) :
    s.started.contains src.name = false := by
  rw [Flow.Linear.store_iff,start_eq] at h
  cases hit : s.started.contains src.name with
  | false => rfl
  | true => rw [ModuleTree.start_once hit] at h; contradiction

end JsProof.Test262.ModuleTreeComposition
