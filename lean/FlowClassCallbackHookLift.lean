import FlowClassCallbackHookRun
import FlowClassSearchMethods
import FlowClassLinearFallback

/-! Use private request-free code for each primitive operation. The
    log changes only at observations made by the shared callback algorithm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Callback.Replacement
open Objects.ArrayCallback (Ops Event)
open Profile (Store Input Call)
variable {S A : Type} {ops : Ops S}

abbrev Direct (S : Type) := Effects (Profile.State S) Empty

def system : System (Profile.State S) Empty Reply := plain Empty.elim

def operation (x : ObjectEffect.Code S Empty Empty A) : Job (Profile.State S) Empty A :=
  RequestFree.embed ((Profile.LinearStore.memory.embed x).bind fun c =>
    .done (Observation.exit id c))

theorem operation_exact {p : ObjectEffect.Code S Empty Empty A} {ref : ObjectEffect.Operation S A}
    {f : Profile.Task S A} (implemented : Effect.Implements Linear.machine p ref)
    (paired : ∀ h, Profile.Flat ops h f (ref h) id) :
    Same system (Profile.machine ops) (operation p) f := by
  rintro ⟨h,log⟩ out t
  rw [operation,RequestFree.runs_iff (src := Linear.machine),Linear.runs_iff,Linear.sequence,
    Linear.Cell.embedded,Corresponds.exact_iff.mp (paired h log)]
  change (((Linear.effect p h).map _) >>= _) = _ ↔ _
  rw [Linear.effect_of_implements implemented]
  cases ref h with
  | none => rfl
  | some r => cases r; rfl

def note (q : Loop) (p : Objects.ArrayCallback.Progress) (k : Nat) (slot : Exit (Option Val)) :
    Plan (Profile.State S) Empty Reply Unit :=
  match Observation.record slot with
  | none => .blocked "unrepresentable probe completion"
  | some v => .read fun s => .write {s with log := ⟨k,v,q.plan p k v⟩ :: s.log} (.done ())

theorem note_exact (q p k slot) :
    Same system (Profile.machine ops) (note q p k slot) (Profile.note q p k slot) := by
  rw [note,Profile.note]
  cases Observation.record slot with
  | none => exact Same.blocked _
  | some =>
    apply Same.read
    intro _
    apply Same.write
    exact Same.done _

structure Methods (S : Type) where
  base : IndexSearch.Methods S Empty Empty
  invoke : Call → ObjectEffect.Code S Empty Empty Val
  allocate : Nat → Nat → ObjectEffect.Code S Empty Empty Nat
  create : Nat → Nat → Val → ObjectEffect.Code S Empty Empty Unit

structure Models (m : Methods S) (ops : Ops S) : Prop where
  base : IndexSearch.Models Linear.machine m.base ops.base
  invoke : ∀ c, Effect.Implements Linear.machine (m.invoke c) (fun h => ops.invoke h c)
  allocate : ∀ i n, Effect.Implements Linear.machine (m.allocate i n) (fun h => ops.allocate h i n)
  create : ∀ i k v, Effect.Implements Linear.machine (m.create i k v) (fun h => ops.create h i k v)

end JsProof.Flow.Callback.Replacement
