import FlowClassReturnBase

/-! Only the first successful receiver binding runs the derived field.
    An arrow uses the same binding as a direct call to super. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def field (id : ObjectId) (name : String) : Status :=
  (increment name).bind fun n =>
  (define id "field" (numeric n)).bind fun _ =>
  (record (.field n)).bind fun _ => .done .normal

def bindReceiver (key : Option String) (id : ObjectId) : Status :=
  .read fun s =>
  if s.self.isSome then .done (.raised .repeated)
  else .write {s with self := some id}
    (match key with
     | none => .done .normal
     | some name => field id name)

theorem bindReceiver_iff (key : Option String) (id : ObjectId) :
    Implements machine (bindReceiver key id) (Derived.bindReceiver key id) := by
  intro s out t
  rw [bindReceiver.eq_def,Runs.read_iff,Derived.bindReceiver.eq_def]
  split
  · exact Implements.done _
  · rw [Runs.write_iff]
    cases key with
    | none => exact Implements.done _
    | some name =>
      dsimp only
      rw [field,Runs.bind_iff]
      constructor
      · rintro ⟨n,next,bump,rest⟩
        have first : ({s with self := some id} : State).increment name = some (n,next) :=
          (increment_iff _).mp bump
        obtain ⟨⟨⟩,_,set,last⟩ := Runs.bind_iff.mp rest
        obtain ⟨_,made,rfl⟩ := define_iff.mp set
        rw [record,update_bind] at last
        cases last
        rw [first]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [made]; rfl
      · intro ok
        obtain ⟨⟨n,next⟩,first,rest⟩ := splitBind ok
        obtain ⟨_,made,last⟩ := splitBind rest
        cases last
        exact ⟨n,next,(increment_iff _).mpr first,Runs.bind_iff.mpr
          ⟨(),_,define_iff.mpr ⟨_,made,rfl⟩,update_bind.mpr .done⟩⟩

def superCall (d : Definition) : Status :=
  (record .superCall).bind fun _ =>
  match d.parent with
  | none => .done (.raised .invalidBase)
  | some p => (request p).bind (bindReceiver d.field)

theorem superCall_iff (d : Definition) :
    Implements machine (superCall d) (Derived.superCall d) := by
  intro s out t
  rw [superCall,record,update_bind,Derived.superCall]
  cases d.parent with
  | none => exact Implements.done _
  | some p =>
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨id,mid,first,more⟩
      have invoked : runBase p (s.note .superCall) = some (id,mid) := (request_iff _).mp first
      rw [invoked]
      exact (bindReceiver_iff _ _).mp more
    · intro ok
      obtain ⟨⟨_,_⟩,first,rest⟩ := splitBind ok
      exact ⟨_,_,(request_iff _).mpr first,(bindReceiver_iff _ _).mpr rest⟩

theorem repeated {d : Definition} {p : Parent} {s t : State} {id original : ObjectId}
    (present : d.parent = some p)
    (called : Runs machine (request p) (s.note .superCall) id t)
    (bound : t.self = some original) :
    Runs machine (superCall d) s (.raised .repeated) t :=
  (superCall_iff d).mpr (super_after_base present ((request_iff p).mp called) bound)

def invoke (d : Definition) : Option String → Status
  | none => superCall d
  | some name => .read fun s =>
    match s.arrow with
    | some (.variable x,_) => if name == x then superCall d else .blocked "different closure"
    | _ => .blocked "missing local closure"

theorem invoke_iff (d : Definition) (alias : Option String) :
    Implements machine (invoke d alias) (Derived.invoke d alias) := by
  intro s out t
  rw [Derived.invoke.eq_def]
  cases alias with
  | none => exact superCall_iff _
  | some name =>
    rw [invoke,Runs.read_iff]
    dsimp only
    rcases s.arrow with _ | ⟨stored,id⟩
    · exact Implements.blocked _
    cases stored with
    | property => exact Implements.blocked _
    | «variable» x =>
      dsimp only [guard]
      split
      · exact superCall_iff _
      · exact Implements.blocked _

end JsProof.Test262.Classes.ReturnFlow
