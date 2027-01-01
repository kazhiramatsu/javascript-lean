import FlowClassReturnSuper

/-! Read this after recording the return expression, with a distinct
    uninitialized-receiver exception. An object result can be retained
    by a binding and later compared by identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def evalReturn (term : Term) : Status :=
  (record .returns).bind fun _ =>
  match term with
  | .literal v => .done (.returned (.primitive v))
  | .symbol => .done (.returned (.symbol 0))
  | .self =>
    (record .readThis).bind fun _ => .read fun s =>
      match s.self with
      | none => .done (.raised .readThis)
      | some id => .done (.returned (.object id))
  | .fresh target =>
    (allocate {prototype := some objectPrototype}).bind fun id =>
    match target with
    | none => .done (.returned (.object id))
    | some name => fetch (fun s => s.variable name) fun
      | .value _ =>
        (update (fun s => s.write name (.value (.object id)))).bind fun _ =>
        .done (.returned (.object id))
      | _ => .blocked "missing return destination"

theorem evalReturn_iff (term : Term) :
    Implements machine (evalReturn term) (fun s => Derived.evalReturn s term) := by
  intro s out t
  dsimp only [evalReturn,Derived.evalReturn]
  rw [record,update_bind]
  cases term with
  | literal | symbol => exact Implements.done _
  | self =>
    rw [record,update_bind,Runs.read_iff]
    dsimp only [State.note]
    cases s.self <;> exact Implements.done _
  | fresh key =>
    rw [allocate_bind]
    cases key with
    | none => exact Implements.done _
    | some dest =>
      dsimp only
      rw [fetch,Runs.read_iff]
      dsimp only [State.withHeap,State.note,State.variable]
      cases lookup dest s.env.vars with
      | none => exact Implements.blocked _
      | some c =>
        cases c with
        | value => rw [update_bind]; exact Implements.done _
        | _ => exact Implements.blocked _

def access (d : Definition) : Derived.Access → Status
  | .readThis =>
    (record .readThis).bind fun _ => .read fun s =>
      if s.self.isSome then .done .normal else .done (.raised .readThis)
  | .invokeSuper => superCall d

def accessed (d : Definition) (a : Derived.Access) (s : State) : Option Outcome :=
  match a with
  | .readThis => some (readThis s)
  | .invokeSuper => Derived.superCall d s

private theorem tested (d : Definition) (a : Derived.Access) (s : State) (e : ErrorKind) :
    Derived.test d s e a = (match accessed d a s with
      | some (.raised why,next) => do return (.normal,← next.expected why e)
      | _ => none) := by cases a <;> rfl

theorem access_iff (d : Definition) (a : Derived.Access) :
    Implements machine (access d a) (accessed d a) := by
  intro s out t
  cases a with
  | invokeSuper => exact superCall_iff d
  | readThis =>
    rw [access,record,update_bind,Runs.read_iff]
    obtain ⟨_,_,_,self,_,_⟩ := s
    cases self <;> exact Implements.done _

def test (d : Definition) (e : ErrorKind) (a : Derived.Access) : Status :=
  (access d a).bind fun
    | .raised why => (expect why e).bind fun _ => .done .normal
    | _ => .blocked "missing expected exception"

theorem test_iff (d : Definition) (e : ErrorKind) (a : Derived.Access) :
    Implements machine (test d e a) (fun s => Derived.test d s e a) := by
  intro s out t
  dsimp only [test]
  rw [Runs.bind_iff,tested]
  constructor
  · rintro ⟨status,u,called,rest⟩
    have called := (access_iff _ _).mp called
    rw [called]
    cases status with
    | raised why =>
      obtain ⟨⟨⟩,_,checked,done⟩ := Runs.bind_iff.mp rest
      cases done
      dsimp only
      rw [expect_iff.mp checked]
      rfl
    | _ => cases rest
  · cases found : accessed d a s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨status,u⟩ := pair
      intro ok
      cases status with
      | raised why =>
        obtain ⟨_,checked,done⟩ := splitBind ok
        cases done
        exact ⟨_,_,(access_iff _ _).mpr found,Runs.bind_iff.mpr
          ⟨(),_,expect_iff.mpr checked,.done⟩⟩
      | _ => cases ok

end JsProof.Test262.Classes.ReturnFlow
