import Test262DescriptorRecoveryStop

/-! Catch bodies may inspect the receiver before or after checking
the caught value. The only entered handler has a genuine TypeError.
A flag binding receives the Boolean result of that instanceof test. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts (Store Statement Action Sequence declared)
open Objects.Assign (bind_some_iff)

def record (h : Store) : Option String → Option Store
  | none => some h
  | some x => do
    let _ ← DescriptorScripts.lookup h x
    return DescriptorScripts.bindName h x (DescriptorScripts.boolean true)

def Recorded (h : Store) (name : Option String) (t : Store) :=
  match name with
  | none => h = t
  | some x => ∃ old, DescriptorScripts.lookup h x = some old ∧
      DescriptorScripts.bindName h x (DescriptorScripts.boolean true) = t

theorem record_iff : record h name = some t ↔ Recorded h name t := by
  cases name with
  | none => exact Option.some_inj
  | some x =>
    rw [record,Recorded]
    constructor
    · intro ok
      obtain ⟨v,hit,last⟩ := bind_some_iff.mp ok
      exact ⟨v,hit,Option.some.inj last⟩
    · rintro ⟨_,hit,rfl⟩
      exact bind_some_iff.mpr ⟨_,hit,rfl⟩

theorem Recorded.no_heap_write (ok : Recorded h name t) : t.nodes = h.nodes := by
  cases name with
  | none => exact congrArg (fun s : Store => s.nodes) (Eq.symm ok)
  | some x => obtain ⟨_,_,rfl⟩ := ok; rfl

def setup (h : Store) : Block → Store
  | .plain s => declared h s
  | .attempt _ c => c.after.foldl declared (c.before.foldl declared h)

def step (strict helper : Bool) (h : Store) : Block → Option Store
  | .plain s => DescriptorScripts.step strict helper h s
  | .attempt actions c => do
    let caught ← DescriptorFlow.callback strict false h actions
    let a ← DescriptorScripts.run strict helper caught c.before
    let b ← record a c.record
    DescriptorScripts.run strict helper b c.after

def Recovered (strict helper : Bool) (h : Store) (actions : List Action)
    (c : Handler) (t : Store) :=
  ∃ caught a b, Stopped strict h actions caught ∧ Sequence strict helper caught c.before a ∧
    Recorded a c.record b ∧ Sequence strict helper b c.after t

def Applies (strict helper : Bool) (h : Store) (x : Block) (t : Store) :=
  match x with
  | .plain s => DescriptorScripts.Acts strict helper h s t
  | .attempt actions c => Recovered strict helper h actions c t

theorem step_iff : step strict helper h x = some t ↔ Applies strict helper h x t := by
  cases x with
  | plain _ => exact DescriptorScripts.step_iff
  | attempt actions c =>
    rw [step,Applies]
    constructor
    · intro ok
      obtain ⟨caught,failed,rest⟩ := bind_some_iff.mp ok
      obtain ⟨a,first,rest⟩ := bind_some_iff.mp rest
      obtain ⟨b,mark,last⟩ := bind_some_iff.mp rest
      exact ⟨caught,a,b,stopped_iff.mp failed,DescriptorScripts.run_iff.mp first,
        record_iff.mp mark,DescriptorScripts.run_iff.mp last⟩
    · rintro ⟨caught,a,b,failed,first,mark,last⟩
      exact bind_some_iff.mpr ⟨caught,stopped_iff.mpr failed,
        bind_some_iff.mpr ⟨a,DescriptorScripts.run_iff.mpr first,
          bind_some_iff.mpr ⟨b,record_iff.mpr mark,DescriptorScripts.run_iff.mpr last⟩⟩⟩

end JsProof.Test262.DescriptorRecovery
