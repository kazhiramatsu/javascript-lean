import Test262PromiseCallableShape

/-!
Resolve the source binding to the function actually installed in the heap. Then check the matching harness and any leading assertions. The descriptor branch runs the existing property helper on this object and carries the resulting heap through to the postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World Probe)

def requested : Test → Option (Key × Probe)
  | .descriptor _ k v w e c => some (k,.descriptor (some v) w e c)
  | _ => none

def finish (h : World) (id : ObjectId) : Option (Key × Probe) → Option World
  | none => some h
  | some (key,q) => do
    let (_,t) ← q.run h id key
    return t

def Finished (h : World) (id : ObjectId) (t : World) : Option (Key × Probe) → Prop
  | none => t = h
  | some (k,q) => ∃ d, q.run h id k = some (d,t)

theorem finish_iff (h : World) (id : ObjectId) (t : World) (q : Option (Key × Probe)) :
    finish h id q = some t ↔ Finished h id t q := by
  cases q with
  | none => exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  | some p =>
    obtain ⟨k,req⟩ := p
    rw [finish,Finished]
    constructor
    · intro h
      obtain ⟨⟨d,u⟩,test,e⟩ := Async.bind_some h
      cases e
      exact ⟨d,test⟩
    · rintro ⟨d,ok⟩
      rw [ok]
      rfl

structure ResultState where
  before : PromiseCallable.Found
  after : World
  deriving Repr

def start (helper : Helpers) : World := {helpers := helper}

def File.checked (f : File) (helper : Helpers) (b : PromiseCallable.Found) :=
  decide (helper = f.test.requires) &&
  decide (b.world.read f.origin.binding = some (.object b.id)) &&
  agrees b.world b.id f.test

def File.run (f : File) (helper : Helpers) : Option ResultState := do
  let b ← acquire (start helper) {} f.origin
  guard (f.checked helper b)
  let t ← finish b.world b.id (requested f.test)
  return ⟨b,t⟩

structure File.Execution (f : File) (helper : Helpers) (out : ResultState) : Prop where
  capture : acquire (start helper) {} f.origin = some out.before
  harness : helper = f.test.requires
  read : out.before.world.read f.origin.binding = some (.object out.before.id)
  checked : agrees out.before.world out.before.id f.test = true
  final : Finished out.before.world out.before.id out.after (requested f.test)

theorem File.run_iff (f : File) (helper : Helpers) (out : ResultState) :
    f.run helper = some out ↔ f.Execution helper out := by
  unfold run checked
  constructor
  · intro eq
    obtain ⟨b,call,eq⟩ := Async.bind_some eq
    obtain ⟨_,gate,eq⟩ := Async.bind_some eq
    obtain ⟨t,finish,eq⟩ := Async.bind_some eq
    cases eq
    obtain ⟨ok,agree⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded gate)
    obtain ⟨required,read⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨call,of_decide_eq_true required,of_decide_eq_true read,agree,
      (finish_iff _ _ _ _).mp finish⟩
  · intro ok
    cases out with
    | mk b t =>
      have test : f.checked helper b = true := by
        unfold checked
        rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
        exact ⟨⟨ok.harness,ok.read⟩,ok.checked⟩
      have call : acquire (start helper) {} f.origin = some b := ok.capture
      have done := (finish_iff b.world b.id t (requested f.test)).mpr ok.final
      rw [call]
      change (guard (f.checked helper b = true) >>= fun _ =>
        finish b.world b.id (requested f.test) >>= fun u => some (ResultState.mk b u)) = _
      rw [test,done]
      rfl

def File.check (f : File) (helper : Helpers) := (f.run helper).isSome

theorem File.check_iff (f : File) (helper : Helpers) :
    f.check helper = true ↔ ∃ out, f.Execution helper out := by
  unfold check
  constructor
  · intro ok
    cases run : f.run helper with
    | none => rw [run] at ok; cases ok
    | some result => exact ⟨_,(f.run_iff _ _).mp run⟩
  · rintro ⟨result,run⟩
    rw [(f.run_iff _ _).mpr run]
    rfl

theorem File.Execution.unique {f : File} {helper : Helpers} {s t : ResultState}
    (a : f.Execution helper s) (b : f.Execution helper t) :
    s = t := Option.some.inj (((f.run_iff _ _).mpr a).symm.trans ((f.run_iff _ _).mpr b))

theorem File.required {f : File} {helper : Helpers} (ok : f.check helper = true) :
    helper = f.test.requires := by
  obtain ⟨_,execution⟩ := (f.check_iff _).mp ok
  exact execution.harness

end JsProof.Test262.PromiseCallable
