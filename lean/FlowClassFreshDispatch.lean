import FlowClassFreshLeaf
import Test262ClassFreshAccess

/-!
Select the super method on the defining home object's parent but dispatch
on the original receiver. Private method reads return a function identity.
For a rebound call, check the brand before replacing the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {fs : Functions} {h t : Store} {fn : Closure} {r : ObjectId}
  {arg : Datum} {key : String} {out : ClassFlow.Reply}

theorem send_leaf {id : ObjectId} :
    Runs (slots fs) (ClassFlow.send 0 id r arg) h out t ↔
      ∃ f, lookup id fs = some f ∧ Fresh.leaf h r arg f.item.body = some (out,t) := by
  rw [ClassFlow.send,Runs.send_iff]
  refine (and_iff_right (by exact trivial)).trans ?_
  change Runs (slots fs) (ClassFlow.choose (lookup id fs) fun f =>
    leaf r arg f.item.body) h out t ↔ _
  rw [ClassFlow.choose_iff]
  exact ⟨fun ⟨f,eq,ran⟩ => ⟨f,eq,(leaf_iff _ _ _).mp ran⟩,
    fun ⟨f,eq,ran⟩ => ⟨f,eq,(leaf_iff _ _ _).mpr ran⟩⟩

theorem super_iff (fs : Functions) (fn : Closure) (r : ObjectId) (key : String) (arg : Datum) :
    Implements (slots fs) (superMethod fn r key arg) (fun h => superCall fs h fn r key arg) := by
  intro h out t
  rw [superMethod,ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff]
  constructor
  · rintro ⟨home,node,run⟩
    obtain ⟨parent,link,run⟩ := ClassFlow.choose_iff.mp run
    rw [ClassFlow.fetch,Runs.read_iff,ClassFlow.choose_iff] at run
    obtain ⟨id,found,call⟩ := run
    obtain ⟨f,selected,ran⟩ := send_leaf.mp call
    simp only [superCall,Option.bind_eq_bind,node,Option.bind_some,link,found,selected]
    exact ran
  · intro ok
    obtain ⟨_,_,_,_,node,link,found,selected,ran⟩ := super_home ok
    exact ⟨_,node,ClassFlow.choose_iff.mpr ⟨_,link,.read (ClassFlow.choose_iff.mpr
      ⟨_,found,send_leaf.mpr ⟨_,selected,ran⟩⟩)⟩⟩

theorem body_iff (fs : Functions) (fn : Closure) (r : ObjectId) (arg : Datum) :
    Implements (slots fs) (body fn r arg) (fun h => runBody fs h fn r arg) := by
  intro h out t
  dsimp only [body,runBody]
  cases fn.item.body with
  | parent key => exact super_iff fs fn r key .undef
  | saveParent label key =>
    exact Flow.ObjectEffect.chain (super_iff fs fn r key arg)
      (g := fun d h => saveData h r label d)
      (k := fun d => save r label d)
      (fun _ => save_iff)
  | _ => exact leaf_iff _ _ _

theorem calls (fs : Functions) : ClassFlow.Invokes (slots fs) 1 (applyFn fs) := by
  intro id r arg
  apply Implements.send (ready := fun _ => trivial)
  intro h out t
  change Runs (slots fs) (ClassFlow.choose (lookup id fs) (fun fn => body fn r arg)) h out t ↔ _
  rw [applyFn]
  cases lookup id fs with
  | none => exact Implements.blocked _
  | some fn => exact body_iff fs fn r arg

def box (x : ClassFlow.Operation Datum) : ClassFlow.Operation V :=
  ClassFlow.transform x (Outcome.map Objects.Value.primitive)

theorem box_iff {x : ClassFlow.Operation Datum} {f : Store → Option Computed}
    (run : Implements (slots fs) x f) :
    Implements (slots fs) (box x) (fun h => asValue (f h)) :=
  ClassFlow.transformed run _

def readPrivate (a : Address) : ClassFlow.Operation V :=
  .read fun h => match findSlot h a with
    | some (.method id) => .done (.normal (.object id))
    | _ => box (ClassFlow.readSlot 1 a)

theorem read_private (fs : Functions) (a : Address) :
    Implements (slots fs) (readPrivate a) (fun h => Fresh.readPrivate fs h a) := by
  intro h result t
  dsimp only
  rw [readPrivate,Runs.read_iff,Fresh.readPrivate]
  have fallback := @box_iff fs _ _ (ClassFlow.read_slot_with (calls fs) a)
  cases findSlot h a with
  | none => exact fallback
  | some slot =>
    cases slot with
    | method => exact Implements.done _
    | _ => exact fallback

def rebind (a : Address) (r : ObjectId) : ClassFlow.Operation V :=
  .read fun h => match findSlot h a with
    | none => .done .typeError
    | some (.method id) => box (ClassFlow.send 1 id r .undef)
    | _ => .blocked "expected a private method"

theorem rebind_iff (fs : Functions) (a : Address) (r : ObjectId) :
    Implements (slots fs) (rebind a r) (fun h => invokeBound fs h a r) := by
  intro h result t
  dsimp only
  rw [rebind,Runs.read_iff,invokeBound]
  cases findSlot h a with
  | none => exact Implements.done _
  | some slot =>
    cases slot with
    | method id => exact box_iff (calls fs id r .undef)
    | _ => exact Implements.blocked _

def execute (req : Request) : ClassFlow.Operation V :=
  match req.instruction with
  | .read => readPrivate req.address
  | .write d => box (ClassFlow.writeSlot 1 req.address d)
  | .invoke => box (ClassFlow.callSlot 1 req.address .undef)
  | .rebind receiver => rebind req.address receiver

theorem execute_iff (req : Request) (fs : Functions) :
    Implements (slots fs) (execute req) (req.execute fs) := by
  intro h result t
  rw [execute,Request.execute]
  cases req.instruction with
  | read => exact read_private fs _
  | write d => exact box_iff (ClassFlow.write_slot_with (calls fs) _ d)
  | invoke => exact box_iff (ClassFlow.call_slot_with (calls fs) _ .undef)
  | rebind i => exact rebind_iff fs _ i

end JsProof.Test262.Classes.FreshFlow
