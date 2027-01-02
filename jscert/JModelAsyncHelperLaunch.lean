import FlowAsyncFromAwait
import Test262AsyncFromHelpersClient

/-!
The test, subject, carrier and check each receive their own promise capability. Installation jobs enter the FIFO before subscriptions to the reported result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Helper
open Test262 Flow.Linear FromSyncComposition
open AsyncFromHelpers (World Kind Log Site first adopt waiting succeed failure)

def carrier (subject check main : Nat) : Command AsyncFromHelpers.Kind Log :=
  allocate.bind fun id =>
    (attach subject (.transfer .carrier id)).bind fun _ =>
      (link id .check).bind fun checked =>
        (Flow.Linear.modify fun s => adopt s checked check .assertion).bind fun _ =>
          on check main .after

theorem carrier_eq (s : World) (subject check main : Nat) :
    store (carrier subject check main) s = (do
      let (id,t) := s.allocated
      let u ← AsyncFromHelpers.link t subject id .carrier
      let (checked,v) ← u.link id .check
      waiting (adopt v checked check .assertion) check main .after) := by
  rw [carrier,store_bind,allocate_eq]
  dsimp only [World.allocated,Option.bind_eq_bind,Option.bind]
  rw [store_then,attach_eq]
  unfold AsyncFromHelpers.link
  generalize AsyncFromSync.Machine.link _ subject _ = advance
  cases advance with
  | none => rfl
  | some pair =>
    dsimp only [Option.bind_eq_bind,Option.bind,pure]
    rw [store_bind,link_eq]
    cases pair.2.link s.tasks.fresh .check with
    | none => rfl
    | some =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_then,modify_eq]
      exact on_eq _ _ _ _

def opening (p : AsyncFromHelpers.Program) (req subject : Nat) : Command AsyncFromHelpers.Kind Log :=
  match p.scenario with
  | .direct _ => Flow.Linear.modify fun s => adopt s req subject .subject
  | .resumed _ _ => on req subject .firstAwait
  | .loop _ => .blocked "invalid assertion client"

theorem opening_eq (p : AsyncFromHelpers.Program) (s : World) (req subject : Nat) :
    store (opening p req subject) s =
      match p.scenario with
      | .direct _ => some (adopt s req subject .subject)
      | .resumed _ _ => waiting s req subject .firstAwait
      | _ => none := by
  unfold opening
  cases p.scenario with
  | direct => rfl
  | resumed => exact on_eq _ _ _ _
  | loop => rfl

def assertion (p : AsyncFromHelpers.Program) (dst : Nat) : Command AsyncFromHelpers.Kind Log :=
  allocate.bind fun check =>
    allocate.bind fun subject =>
      (request p.g first).bind fun req =>
        (opening p req subject).bind fun _ => carrier subject check dst

theorem assertion_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) :
    store (assertion p dst) s = AsyncFromHelpers.throwsAsync p s dst := by
  rw [assertion,store_bind,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,request_eq,AsyncFromHelpers.throwsAsync]
  dsimp only [World.allocated]
  generalize AsyncFromSync.Machine.request _ _ first = r
  cases r with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then,opening_eq]
    cases p.scenario with
    | loop => rfl
    | direct => exact carrier_eq _ _ _ _
    | resumed =>
      cases waiting a.2 a.1 s.tasks.alloc.fresh .firstAwait with
      | none => rfl
      | some => exact carrier_eq _ _ _ _

def enter (p : AsyncFromHelpers.Program) (dst : Nat) : Command AsyncFromHelpers.Kind Log :=
  match p.scenario with
  | .loop _ => submitTo first (AsyncFromHelpers.pull p.g.iter) dst .next
  | _ => assertion p dst

theorem enter_eq (p : AsyncFromHelpers.Program) (s : World) (dst : Nat) :
    store (enter p dst) s = AsyncFromHelpers.main p s dst := by
  unfold enter AsyncFromHelpers.main
  cases p.scenario with
  | loop => exact submitTo_eq _ _ _ _ _
  | direct | resumed => exact assertion_eq _ _ _

def launch (p : AsyncFromHelpers.Program) : Command AsyncFromHelpers.Kind Log :=
  allocate.bind fun dst => (enter p dst).bind fun _ => attach dst .report

def initial : World := {extra := {}}

theorem launch_eq (p : AsyncFromHelpers.Program) :
    store (launch p) initial = p.start := by
  rw [launch,store_bind,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_then,enter_eq]
  change (_ >>= _) = (AsyncFromHelpers.main p initial.allocated.2 initial.allocated.1 >>=
    fun s => do
      let (_,t) ← s.link initial.allocated.1 .report
      pure t)
  change (AsyncFromHelpers.main p initial.allocated.2 initial.allocated.1 >>= _) = _
  cases AsyncFromHelpers.main p initial.allocated.2 initial.allocated.1 with
  | none => rfl
  | some => exact attach_eq _ _ _

end JsProof.JSCert.Registered.Helper
