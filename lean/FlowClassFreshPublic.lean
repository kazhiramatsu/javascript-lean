import FlowClassFreshConstruct
import FlowClassFreshAccess
import Test262ClassFreshCall

/-!
A public call has its own request boundary. It may return a nested
class, expose a private method, update a receiver, or fail abruptly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s t : World} {fn : Closure} {r : ObjectId}
  {args : List V} {out : Objects.Completion V}

def primitive (fn : Closure) (r : ObjectId) (args : List V) : Task (Objects.Completion V) :=
  choose (firstPrimitive args) fun arg => scopedCall (box (body fn r arg))

theorem primitive_iff (fn : Closure) (r : ObjectId) (args : List V) :
    Implements (system enter) (primitive fn r args) (fun s => Fresh.primitive s fn r args) := by
  intro w result t
  dsimp only [primitive,Fresh.primitive]
  rw [choose_iff]
  constructor
  · rintro ⟨arg,first,ran⟩
    obtain ⟨_,run,rfl⟩ := scoped_iff.mp ran
    rw [box,ClassFlow.transform_iff] at run
    obtain ⟨status,h,called,eq⟩ := run
    cases eq
    have done : runBody w.functions w.heap fn r arg = some (status,h) :=
      (body_iff w.functions fn r arg).mp called
    rw [first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [done]; rfl
  · intro ok
    obtain ⟨arg,first,ok⟩ := splitBind ok
    obtain ⟨⟨status,h⟩,called,ok⟩ := splitBind ok
    cases ok
    exact ⟨_,first,scoped_iff.mpr ⟨_,ClassFlow.transform_iff.mpr
      ⟨_,_,(body_iff w.functions fn r arg).mpr called,rfl⟩,rfl⟩⟩

def nested (fn : Closure) (r : ObjectId) : Task (Objects.Completion V) :=
  choose fn.ctx.child fun child =>
  if child.factory then
    (inner fn.ctx.env fn.ctx.owner r child).bind fun info => .done (.normal (.object info.cls.ctor))
  else .blocked "expected a nested class factory"

def enterPublic : Handler := fun fn r args =>
  match fn.item.body with
  | .access a => access a fn.ctx r args
  | .nested => nested fn r
  | _ => primitive fn r args

theorem enter_iff (fn : Closure) (r : ObjectId) (args : List V) :
    Implements (system enter) (enterPublic fn r args) (fn.publicCall r args) := by
  intro w out t
  rw [enterPublic,Closure.publicCall]
  cases fn.item.body with
  | access a => exact invoke_access a _ _ _
  | nested =>
    dsimp only [nested]
    cases fn.ctx.child with
    | none => exact Implements.blocked _
    | some c =>
      dsimp only [choose,Option.bind_eq_bind,Option.bind_some,guard]
      cases c.factory with
      | false => exact Implements.blocked _
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl]
        dsimp only [pure,Option.bind_some]
        rw [following (inner_iff _ _ _ _)]
        cases innerClass w fn.ctx.env fn.ctx.owner r c with
        | none => exact ⟨False.elim,fun bad => by cases bad⟩
        | some pair => obtain ⟨_,_⟩ := pair; exact Implements.done _
  | _ => exact primitive_iff _ _ _

abbrev expand := expandUsing enterPublic
abbrev machine := system enterPublic

def call (fn : Closure) (r : ObjectId) (args : List V) : Task (Objects.Completion V) :=
  .request (.publicCall fn r args) fun
    | .result v => .done v
    | .scalar _ => .blocked "unexpected private reply"

theorem call_iff (fn : Closure) (r : ObjectId) (args : List V) :
    Implements machine (call fn r args) (fn.publicCall r args) := by
  intro w out u
  rw [call,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    obtain ⟨result,_,called,done⟩ := Runs.bind_iff.mp run
    cases done
    cases last
    exact (enter_iff _ _ _).mp called
  · intro ok
    exact ⟨trivial,.result out,u,Runs.bind_iff.mpr ⟨out,u,(enter_iff _ _ _).mpr ok,.done⟩,.done⟩

theorem call_access {a : Access} (entry : fn.item.body = .access a) :
    Runs machine (call fn r args) s out t ↔ Executed a fn.ctx r args s (out,t) := by
  rw [call_iff,Closure.publicCall,entry]
  exact (invoke_access (enter := enterPublic) a _ _ _).symm.trans access_iff

end JsProof.Test262.Classes.FreshFlow
