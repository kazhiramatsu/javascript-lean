import JModelAsyncMachine
import Test262GeneratorEnter

/-!
Ordinary calls go directly to the body. A generator call installs the
suspended iterator, resolves next on its prototype chain, resumes the
body on that heap and allocates the completed iterator result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorInvocation
open Flow.Linear AsyncMachine Test262
open GeneratorMeta (key)
open GeneratorEnter (Body Ticket calls stage make Resumed Ran)
open Objects (Heap)

variable {S : Type} {f : Body S} {s t : Heap S} {g : Bool}

def allocate : Code (Heap S) (Ticket S) :=
  emit fun h => (stage h,(stage h).h)

def lookup (a : Ticket S) : Code (Heap S) Unit :=
  .read fun h =>
  match Objects.get calls h a.receiver (key "next") (.object a.receiver) 3 with
  | some (.normal (.object fn),u) => insist (decide (fn = a.nextFn)) (.write u (.done ()))
  | _ => .blocked "next does not resolve to the staged function"

theorem lookup_result (h : Heap S) :
    effect (lookup (stage h)) (stage h).h = some ((),(stage h).h) := by
  rw [lookup,effect,Objects.get_iff.mp (GeneratorEnter.accessed h calls)]
  simp only [decide_eq_true_eq,insist]
  rfl

def deliver : Code (Heap S) Unit :=
  emit fun h => ((),(make h .undef true).2)

def invoke (g : Bool) (f : Body S) : Code (Heap S) Unit :=
  if g then
    allocate.bind fun ticket =>
    (lookup ticket).bind fun _ =>
    (AsyncMachine.modify f).bind fun _ => deliver
  else AsyncMachine.modify f

theorem stages : Ends (invoke true f) s () t ↔
    ∃ u, f (stage s).h = some u ∧ (make u .undef true).2 = t := by
  rw [relation,runs_iff,invoke,ite_eq_left rfl,sequence,allocate,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,lookup_result]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
  cases f (stage s).h with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind,effect]
    rw [deliver,emit_effect]
    constructor
    · intro h; cases h; exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,same,rfl⟩; cases same; rfl

theorem invoked : Ends (invoke g f) s () t ↔ Ran f s g t := by
  constructor
  · intro h
    cases g with
    | false => exact .ordinary (modify_iff.mp h)
    | true =>
      obtain ⟨u,ran,rfl⟩ := stages.mp h
      exact .generator _ (GeneratorEnter.accessed s calls) ran (GeneratorEnter.invoked ran)
  · intro h
    cases h with
    | ordinary ran => exact modify_iff.mpr ran
    | generator _ _ ran _ => exact stages.mpr ⟨_,ran,rfl⟩

theorem result : Ends (invoke g f) s () t ↔ GeneratorEnter.run g f s = some t := by
  constructor
  · intro h
    cases invoked.mp h with
    | ordinary ran => exact ran
    | generator u _ ran _ =>
      simp only [GeneratorEnter.run,GeneratorEnter.complete,ran]
      rfl
  · exact fun run => invoked.mpr (GeneratorEnter.ran run)

end JsProof.JSCert.Registered.GeneratorInvocation
