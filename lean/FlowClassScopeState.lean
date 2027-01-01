import FlowClassLayout
import FlowComponent
import Test262PrivateScopeInstall

/-!
During class evaluation the heap component supplies links and slot
installation. Allocation of a private function or a public closure
also changes the corresponding lexical table in the enclosing state.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

abbrev InitStep := Flow.Plan State ClassFlow.Dispatch ClassFlow.Reply

def objectPart : Flow.Component Store ClassFlow.Dispatch ClassFlow.Reply
    State ClassFlow.Dispatch ClassFlow.Reply where
  view := State.heap
  put := fun s h => {s with heap := h}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := id
  pack := id
  unpack := some
  roundtrip := fun _ => rfl

def initExpand : Flow.Expansion State ClassFlow.Dispatch ClassFlow.Reply :=
  fun q => objectPart.lift id (ClassFlow.expand q)

abbrev initMachine := Flow.plain initExpand

theorem object_fits : objectPart.Fits ClassFlow.machine initMachine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {α β : Type} {s t : State} {a : α}

def inStore (op : ProgramStep α) : InitStep α := objectPart.lift id op

theorem in_store {op : ProgramStep α} :
    Runs initMachine (inStore op) s a t ↔
      ∃ h, Runs ClassFlow.machine op s.heap a h ∧ {s with heap := h} = t := by
  rw [inStore,object_fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,same⟩ => ⟨_,run,same⟩,fun ⟨_,run,same⟩ => ⟨_,_,run,rfl,same⟩⟩

def instantiate (fn : FunctionBody) : InitStep ObjectId :=
  .action (fun s => some (s.allocate fn)) "private function allocation"

theorem instantiate_iff {fn : FunctionBody} :
    Implements initMachine (instantiate fn) (fun s => some (s.allocate fn)) :=
  Implements.action _ _

theorem allocate_bind {fn : FunctionBody} {cont : ObjectId → InitStep α} :
    Runs initMachine ((instantiate fn).bind cont) s a t ↔
      Runs initMachine (cont (s.allocate fn).1) (s.allocate fn).2 a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨i,u,first,last⟩
    obtain ⟨rfl,rfl⟩ := ClassFlow.pair_iff.mp (Option.some.inj (instantiate_iff.mp first))
    exact last
  · exact fun ok => ⟨_,_,instantiate_iff.mpr rfl,ok⟩

def putSlot (owner r : ObjectId) (name : String) (slot : Slot) : InitStep Unit :=
  inStore <| Flow.ObjectEffect.normal
    (Flow.ObjectEffect.lift (fun h => some (install h ⟨r,owner,name⟩ slot))) .done

theorem put_slot {owner r : ObjectId} {name : String} {slot : Slot} :
    Runs initMachine (putSlot owner r name slot) s () t ↔
      ∃ h, install s.heap ⟨r,owner,name⟩ slot = (.normal (),h) ∧ {s with heap := h} = t := by
  rw [putSlot,in_store]
  constructor
  · rintro ⟨h,ran,same⟩
    obtain ⟨_,_,first,last⟩ := Flow.ObjectEffect.normal_iff.mp ran
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp last
    exact ⟨_,Option.some.inj (Runs.action_iff.mp first),same⟩
  · rintro ⟨h,step,same⟩
    exact ⟨h,Flow.ObjectEffect.normal_iff.mpr ⟨(),h,Runs.action_iff.mpr
      (congrArg some step),.done⟩,same⟩

def field (owner r : ObjectId) (name : String) : Initializer → InitStep Unit
  | .data d => putSlot owner r name (.field d)
  | .function v => (instantiate (.literal (.constant v))).bind fun fid =>
      putSlot owner r name (.method fid)

theorem field_iff {owner r : ObjectId} {name : String} {init : Initializer} :
    Runs initMachine (field owner r name init) s () t ↔
      initializeOne owner r s name init = some t := by
  have outcome (u : State) (slot : Slot) :
      Runs initMachine (putSlot owner r name slot) u () t ↔
        (do let (.normal (),h) := install u.heap ⟨r,owner,name⟩ slot | none
            some {u with heap := h}) = some t := by
    rw [put_slot]
    cases install u.heap ⟨r,owner,name⟩ slot with
    | mk c h =>
      cases c with
      | normal =>
        constructor
        · rintro ⟨_,eq,rfl⟩; cases eq; rfl
        · exact fun ok => ⟨h,rfl,Option.some.inj ok⟩
      | _ => exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun bad => by cases bad⟩
  rw [field.eq_def,initializeOne.eq_def]
  cases init with
  | data => exact outcome _ _
  | function =>
    dsimp only
    rw [allocate_bind]
    exact outcome _ _

def fields (owner r : ObjectId) : List (String × Initializer) → InitStep Unit
  | [] => .done ()
  | (name,init)::rest => (field owner r name init).bind fun _ => fields owner r rest

theorem fields_iff {owner r : ObjectId} {xs : List (String × Initializer)} :
    Runs initMachine (fields owner r xs) s () t ↔ initializeFields owner r s xs = some t := by
  induction xs generalizing s with
  | nil => rw [fields,initializeFields,Runs.done_iff,and_iff_right rfl,Option.some.injEq]
  | cons x xs ih =>
    obtain ⟨name,init⟩ := x
    rw [fields,initializeFields,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,rest⟩; rw [field_iff.mp first]; exact ih.mp rest
    · cases first : initializeOne owner r s name init with
      | none => intro bad; cases bad
      | some u => exact fun ok => ⟨(),_,field_iff.mpr first,ih.mpr ok⟩

def initializeSide (side : Side) (owner r : ObjectId) : InitStep Unit :=
  (inStore (Flow.ObjectEffect.normal (ClassFlow.methods r owner side.methods) .done)).bind
    fun _ => fields owner r side.fields

theorem initialize_side {owner r : ObjectId} {side : Side} :
    Runs initMachine (initializeSide side owner r) s () t ↔ side.run owner r s = some t := by
  rw [initializeSide,Runs.bind_iff,Side.run]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨h,install,rfl⟩ := in_store.mp first
    obtain ⟨_,_,made,done⟩ := Flow.ObjectEffect.normal_iff.mp install
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
    rw [Option.some.inj ((ClassFlow.methods_iff ..).mp made)]
    exact fields_iff.mp last
  · cases first : addMethods r owner s.heap side.methods with
    | mk c h =>
      cases c with
      | normal =>
        exact fun ok => ⟨(),_,in_store.mpr ⟨h,Flow.ObjectEffect.normal_iff.mpr
          ⟨(),h,(ClassFlow.methods_iff ..).mpr (congrArg some first),.done⟩,rfl⟩,fields_iff.mpr ok⟩
      | _ => intro bad; cases bad

end JsProof.Test262.Classes.ScopeFlow
