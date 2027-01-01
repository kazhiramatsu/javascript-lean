import FlowClassComputedGet

/-!
A setter's return value is discarded. Successful strict assignment
produces the argument itself. Missing, inherited and writable data cases
use ordinary receiver-side update or creation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)

open ClassFlow (ProgramStep machine choose)

def callSetter (id r : ObjectId) (arg : Datum) : ProgramStep Objects.Value :=
  (runBody id r arg).bind fun _ => .done (.primitive arg)

def putData (r : ObjectId) (k : Key) (arg : Datum) : ProgramStep Objects.Value :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
    writeData h k (.primitive arg) (.object r)) fun
    | true => .done (.primitive arg)
    | false => .blocked "strict assignment rejected"

def update (r : ObjectId) (k : Key) (arg : Datum) :
    Option Descriptor → ProgramStep Objects.Value
  | some (.accessor _ (some setter) ..) => callSetter setter r arg
  | some (.accessor _ none ..) | some (.data _ false ..) =>
    .blocked "strict assignment rejected"
  | none | some (.data _ true ..) => putData r k arg

def assign (r : ObjectId) (k : Key) (arg : Datum) : ProgramStep Objects.Value :=
  locate r k (update r k arg)

variable {h t : Store} {v : Objects.Value} {id r : ObjectId} {d : Option Descriptor}
  {k : Key} {arg : Datum}

theorem setter_iff :
    Runs machine (callSetter id r arg) h v t ↔
      strictResult (.primitive arg) (Outcome.map (fun _ => true)
        (calls id (.object r) [.primitive arg] h)) = (.normal v,t) := by
  rw [callSetter,Runs.bind_iff]
  dsimp only [calls]
  constructor
  · rintro ⟨x,u,ran,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    rw [run_body.mp ran]
    rfl
  · cases eq : applyCode 1 id r arg h with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | throwValue | typeError => intro bad; cases bad
      | normal x =>
        intro ok
        cases ok
        exact ⟨_,_,run_body.mpr eq,.done⟩

theorem put_data :
    Runs machine (putData r k arg) h v t ↔
      (writeData h k (.primitive arg) (.object r)).map (strictResult (.primitive arg)) =
        some (.normal v,t) := by
  rw [putData,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨b,u,ran,last⟩
    rw [Flow.ObjectEffect.lift,Runs.action_iff] at ran
    rw [ran]
    cases b with
    | false => cases last
    | true =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      rfl
  · cases eq : writeData h k (.primitive arg) (.object r) with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | throwValue | typeError => intro bad; cases bad
      | normal b =>
        cases b with
        | false => intro bad; cases bad
        | true =>
          intro ok
          cases ok
          exact ⟨_,_,Flow.Runs.action_iff.mpr eq,.done⟩

theorem update_iff :
    Runs machine (update r k arg d) h v t ↔
      (writeDescriptor calls h k (.primitive arg) (.object r) d).map
        (strictResult (.primitive arg)) = some (.normal v,t) := by
  cases d with
  | none => exact put_data
  | some desc =>
    cases desc with
    | data _ w =>
      cases w with
      | false => constructor <;> intro bad <;> cases bad
      | true => exact put_data
    | accessor _ setter =>
      cases setter with
      | none => constructor <;> intro bad <;> cases bad
      | some id =>
        rw [writeDescriptor,Option.map_some,Option.some.injEq]
        exact setter_iff

theorem assign_iff :
    Runs machine (assign r k arg) h v t ↔
      strictSet calls h r k (.primitive arg) (.object r) h.nodes.length = some (.normal v,t) := by
  rw [assign,locate,ClassFlow.fetch,Runs.read_iff,strictSet,Objects.set]
  cases search h r k h.nodes.length with
  | none => constructor <;> intro bad <;> cases bad
  | some path => exact update_iff

def access (r : ObjectId) (k : Key) : Access → ProgramStep Objects.Value
  | .get => read r k
  | .assign rhs => assign r k rhs.datum
  | .invoke => invoke r k

theorem access_iff {op : Access} :
    Runs machine (access r k op) h v t ↔ applyAccess h r k op = some (.normal v,t) := by
  cases op with
  | get => exact read_iff
  | assign => exact assign_iff
  | invoke => exact invoke_iff

end JsProof.Test262.Classes.ComputedFlow
