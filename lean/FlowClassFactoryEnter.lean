import FlowClassFactoryPair

/-! Each new expression reads the current prototype. The receiver is allocated on the heap returned by the read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ConstructorPair
open Objects
open Objects.Strings.Factory
open Test262.BoxedMethod.MethodFlow (fire dispatches)
open Linear (machine emit effect)
variable {S : Type}

def prototype (call : Calls S) (keys : Keys) (fn : ObjectId) : Code S ObjectId :=
  (OrdinaryAccess.get (fire call) fn keys.prototype (.object fn) 3).bind fun
    | .normal (.object p) => .done p
    | _ => .blocked "expected an object-valued prototype"

theorem prototype_iff {call : Calls S} {keys fn h p t} :
    Runs machine (prototype call keys fn) h p t ↔ Strings.Factory.Read call keys h fn p t := by
  rw [prototype,Runs.bind_iff,Strings.Factory.Read,Objects.get_iff,← OrdinaryAccess.get_iff (dispatches call)]
  constructor
  · rintro ⟨status,u,first,last⟩
    cases status with
    | normal v =>
      cases v with
      | object i => cases last; exact first
      | _ => cases last
    | _ => cases last
  exact fun seen => ⟨_,_,seen,.done⟩

def enterPlan (call : Calls S) (keys : Keys) (fn : ObjectId) : Code S ObjectId :=
  (prototype call keys fn).bind fun p =>
  emit (fun t => t.allocate (instanceNode p))

theorem enter_iff {call : Calls S} {keys fn h i t} :
    Runs machine (enterPlan call keys fn) h i t ↔ Entered call keys h fn i t := by
  rw [enterPlan,Runs.bind_iff]
  constructor
  · rintro ⟨p,u,first,last⟩
    rw [Linear.runs_iff,Linear.emit_effect,Option.some.injEq] at last
    cases last
    exact ⟨p,u,prototype_iff.mp first,rfl,u.allocate_fresh (instanceNode p),u.node_allocate (instanceNode p)⟩
  rintro ⟨p,u,seen,alloc,_⟩
  exact ⟨p,u,prototype_iff.mpr seen,Linear.runs_iff.mpr (congrArg some alloc)⟩

end JsProof.Flow.ConstructorPair
