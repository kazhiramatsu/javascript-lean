import FlowModuleNamespaceTerm

/-!
Record a class only after binding initialization. During construction
read the captured base's receiver anew. A super setter writes its own
destination in the declaring module, while a data assignment uses the
receiver's current namespace descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamespaceComposition
open ModuleNamespace (World Item Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleNamespace (Base Constructor)
open ModuleLive (V Env)

def install (owner x : String) (ctor : Constructor) : Code Unit :=
  let loc := Modules.Binding.mk owner x
  (ModuleLocals.initializeSlot locals loc (.callable loc x (.classDecl none none))).bind fun _ =>
    record fun s => {s with constructors := (loc,ctor) :: s.constructors}

def extend (owner x parent key : String) (v : Values.Datum) : Code Unit :=
  (query fun s => ModuleNamespace.constructorAt s owner parent).bind fun
    | .base b => install owner x (.derived b key v)
    | .derived .. => .blocked "expected base constructor"

def viaSuper (db : Modules.Table) (m : String) (b : Base) (key : String)
    (v : V) : Flow.Linear.Code Env (ModuleNamespace.Outcome V) :=
  match ModuleNamespace.methodFor b key with
  | some setter =>
    let rhs := if setter.useReceiver then V.space m else v
    (ModuleLiveComposition.assign ⟨b.location.owner,setter.destination⟩ rhs).bind fun
      | .raised e => .done (.error e)
      | .value _ => .done (.ok (.space m))
  | none =>
    (query fun s => ModuleNamespace.receiverWrite db s m key v).bind fun
      | .error e => .done (.error e)
      | .ok false => .done (.error .typeError)
      | .ok true => .done (.ok (.space m))

def construct (db : Modules.Table) (owner x : String) : Code (ModuleNamespace.Outcome V) :=
  (query fun s => ModuleNamespace.constructorAt s owner x).bind fun
    | .base .. => .blocked "expected derived constructor"
    | .derived b key rhs =>
      (query fun s => ModuleNamespace.localValue s b.location.owner b.receiver).bind fun
        | .error e => .done (.error e)
        | .ok (.plain (.space m)) => locals.lift id (viaSuper db m b key (.scalar rhs))
        | _ => .blocked "expected namespace receiver"

def newExpression (db : Modules.Table) (owner x : String) (expected : Option Runtime.Error) :
    Code Unit :=
  (construct db owner x).bind fun out =>
    insist (ModuleNamespace.matchesExpected expected out) <|
      record fun s => {s with checks := s.checks + (if expected.isSome then 1 else 0)}

theorem install_eq (owner x : String) (ctor : Constructor) (s : World) :
    effect (install owner x ctor) s =
      (ModuleNamespace.install s owner x ctor).map (Prod.mk ()) := by
  unfold install ModuleNamespace.install
  dsimp only
  rw [Flow.Linear.sequence,ModuleLocals.initialize_eq]
  change (_root_.Option.map _ (ModuleLive.initializeValue s.locals ⟨owner,x⟩
    (.callable ⟨owner,x⟩ x (.classDecl none none))) >>= _) = _
  cases ModuleLive.initializeValue s.locals ⟨owner,x⟩ (.callable ⟨owner,x⟩ x (.classDecl none none))
    <;> rfl

theorem extend_eq (owner x parent key : String) (value : Values.Datum) (s : World) :
    effect (extend owner x parent key value) s =
      (ModuleNamespace.extend s owner x parent key value).map (Prod.mk ()) := by
  rw [extend,ModuleNamespace.extend,after_query]
  rcases ModuleNamespace.constructorAt s owner parent with _|⟨b⟩|⟨_,_,_⟩
  · rfl
  · exact install_eq owner x (.derived b key value) s
  · rfl

theorem viaSuper_eq (db : Modules.Table) (m : String) (b : Base) (key : String)
    (v : V) (s : Env) :
    effect (viaSuper db m b key v) s = ModuleNamespace.viaSuper db s m b key v := by
  rw [viaSuper,ModuleNamespace.viaSuper]
  cases ModuleNamespace.methodFor b key with
  | none =>
    rw [after_query]
    rcases ModuleNamespace.receiverWrite db s m key v with _|⟨_⟩|⟨_|_⟩ <;> rfl
  | some setter =>
    dsimp only
    rw [Flow.Linear.sequence,ModuleLiveComposition.assign_eq]
    rcases ModuleLive.setValue s ⟨b.location.owner,setter.destination⟩
      (if setter.useReceiver then V.space m else v) with _|⟨_|_,_⟩ <;> rfl

theorem construct_eq (db : Modules.Table) (owner x : String) (s : World) :
    effect (construct db owner x) s =
      (ModuleNamespace.construct db s owner x).map (fun r => (r.1,{s with locals := r.2})) := by
  rw [construct,after_query,ModuleNamespace.construct]
  rcases ModuleNamespace.constructorAt s owner x with _|⟨_⟩|⟨b,key,rhs⟩
  · rfl
  · rfl
  · dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query]
    cases ModuleNamespace.localValue s b.location.owner b.receiver with
    | none => rfl
    | some out =>
      cases out with
      | error => rfl
      | ok item =>
        cases item with
        | plain value =>
          cases value with
          | space m =>
            dsimp only [Option.bind_eq_bind,Option.bind]
            rw [Flow.Linear.lift_eq,viaSuper_eq]
            rfl
          | _ => rfl
        | _ => rfl

theorem new_eq (db : Modules.Table) (owner x : String) (expected : Option Runtime.Error)
    (s : World) :
    effect (newExpression db owner x expected) s =
      (ModuleNamespace.newExpression db owner s x expected).map (Prod.mk ()) := by
  rw [newExpression,Flow.Linear.sequence,construct_eq,ModuleNamespace.newExpression]
  rcases ModuleNamespace.construct db s owner x with _|⟨out,next⟩
  · rfl
  · dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
    cases ModuleNamespace.matchesExpected expected out <;> rfl

end JsProof.Test262.ModuleNamespaceComposition
