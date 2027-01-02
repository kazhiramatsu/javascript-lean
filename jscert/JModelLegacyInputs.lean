import JModelLegacyDispatch
import Test262LegacyAccessors
import FlowObjectAccept

/-!
Resolve the method and its receiver once. Evaluate the property and
the argument in order. The saved receiver is independent of subsequent
changes to the object or its prototype during argument evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open GeneratorMeta (V)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
variable {Q R : Type} {sys : System World Q R}
  {h t : World} {r : Response} {v : V} {c : LegacyAccessors.Call}

abbrev Task (Q R : Type) := Plan World Q R

def inputs (c : LegacyAccessors.Call) : Task Q R Inputs :=
  .read fun h =>
    match c.callee.resolve h with
    | none => .blocked "unsupported accessor callee"
    | some (m,receiver) =>
      (Plan.action (fun s => evaluate s c.property) "unsupported property").bind fun prop =>
        (Plan.action (fun s => evalArg s c.argument) "unsupported argument").bind fun arg =>
          .read fun u => .done ⟨m,receiver,prop,arg,u⟩

theorem supplied {a : Inputs} :
    Runs sys (inputs c) h a t ↔ c.Supplied h a ∧ a.heap = t := by
  rw [inputs,Runs.read_iff]
  cases f : c.callee.resolve h with
  | none =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨⟨bad,_⟩,_⟩
      rw [f] at bad
      cases bad
  | some pair =>
    obtain ⟨m,receiver⟩ := pair
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨prop,s,one,rest⟩
      obtain ⟨arg,u,two,done⟩ := Runs.bind_iff.mp rest
      cases Runs.read_iff.mp done
      exact ⟨⟨f,s,Runs.action_iff.mp one,Runs.action_iff.mp two⟩,rfl⟩
    · rintro ⟨⟨resolved,s,prop,arg⟩,rfl⟩
      rw [f] at resolved
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj resolved)
      exact ⟨_,_,Runs.action_iff.mpr prop,Runs.bind_iff.mpr
        ⟨_,_,Runs.action_iff.mpr arg,.read .done⟩⟩

def invoke (p : Parts LegacyAccessors.State Q R) (c : LegacyAccessors.Call) : Task Q R Response :=
  (inputs c).bind fun a =>
    (dispatch operations p a.method a.receiver a.property a.argument).bind fun result =>
      .read fun u => .write (a.log result u) (.done result)

theorem invoked {p : Parts LegacyAccessors.State Q R} (m : Matches sys operations p) :
    Runs sys (invoke p c) h r t ↔ c.Executed h r t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,args,rest⟩
    obtain ⟨entry,rfl⟩ := supplied.mp args
    obtain ⟨_,u,action,save⟩ := Runs.bind_iff.mp rest
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at save
    obtain ⟨rfl,rfl⟩ := save
    exact ⟨a,u,entry,(dispatched m).mp action,rfl⟩
  · rintro ⟨a,u,entry,action,rfl⟩
    exact ⟨a,_,supplied.mpr ⟨entry,rfl⟩,Runs.bind_iff.mpr
      ⟨_,u,(dispatched m).mpr action,.read (.write .done)⟩⟩

end JsProof.JSCert.Registered.Accessors
