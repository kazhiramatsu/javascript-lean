import FlowAsyncReturnedState

/-! Select a public method before checking the bound receiver's private
    brand. A failed check produces a rejected seed, while a malformed
    lookup has no execution. Capture the actual argument list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open AsyncReturned (Head Receiver classHeap brand privateAddress readMethod)

def prepare (static hidden : Bool) : Code Classes.Store :=
  (value (some (classHeap static hidden))).bind fun h =>
    if !hidden then .done h
    else match Classes.install h (privateAddress (brand static)) (.method 3) with
      | (.normal (),s) => .done s
      | _ => .blocked "failed to install private method"

def dispatch (head : Head) (bound : Receiver) (v : Datum) : Code (Objects.Completion Datum) :=
  match head with
  | .declaration | .named => .done (.normal v)
  | .object =>
    (value (readMethod AsyncReturned.objectLiteral 0)).bind fun fid =>
      if fid = 3 then .done (.normal v) else .blocked "unexpected object method"
  | .klass _ static hidden =>
    (prepare static hidden).bind fun h =>
      (value (readMethod h (brand static))).bind fun
      | 3 => .done (.normal v)
      | 4 => (value (AsyncReturned.access h bound v)).bind fun pair => .done pair.1
      | _ => .blocked "unexpected class method"

def factory (p : AsyncReturned.Program) : Code Client :=
  (dispatch p.head p.bound p.arg).bind fun result =>
    let capture : Code Seed := match result with
      | .normal v => value (some (.selected p.head.hidden ⟨p.code,p.makeFrame v⟩))
      | .typeError => .done .denied
      | .throwValue _ => .blocked "unsupported method completion"
    capture.bind fun seed => .done ⟨seed,p.expected,p.count⟩

variable {m : System}

theorem prepare_exact (static hidden : Bool) :
    Reads m (prepare static hidden) (AsyncReturned.prepare static hidden) := by
  intro s a t
  rw [prepare,Runs.bind_iff]
  have first := @Reads.value _ m (some (classHeap static hidden)) s
  constructor
  · rintro ⟨h,u,step,last⟩
    obtain ⟨eq,rfl⟩ := first.mp step
    cases eq
    cases static <;> cases hidden <;> exact Reads.done.mp last
  · intro h
    refine ⟨_,_,first.mpr ⟨rfl,rfl⟩,?_⟩
    cases static <;> cases hidden <;> exact Reads.done.mpr h

theorem dispatch_exact (head : Head) (bound : Receiver) (v : Datum) :
    Reads m (dispatch head bound v) (head.dispatch bound v) := by
  cases head with
  | declaration | named => exact Reads.done
  | object =>
    intro s a t
    rw [dispatch,Runs.bind_iff]
    constructor
    · rintro ⟨id,u,step,last⟩
      obtain ⟨eq,rfl⟩ := (Reads.value _).mp step
      have h : 3 = id := Option.some.inj eq
      cases h
      exact Reads.done.mp last
    · intro h
      exact ⟨3,s,(Reads.value _).mpr ⟨rfl,rfl⟩,Reads.done.mpr h⟩
  | klass =>
    dsimp only [dispatch,Head.dispatch]
    apply Reads.bind (prepare_exact _ _)
    intro h
    apply Reads.bind (Reads.value _)
    intro fid
    rcases fid with _|(_|(_|(_|(_|n))))
    · exact Reads.fail
    · exact Reads.fail
    · exact Reads.fail
    · exact Reads.done
    · apply Reads.bind (Reads.value _)
      exact fun _ => Reads.done
    · exact Reads.fail

theorem factory_exact (p : AsyncReturned.Program) : Reads m (factory p) p.factory := by
  unfold factory AsyncReturned.Program.factory
  apply Reads.bind (dispatch_exact _ _ _)
  intro result
  cases result with
  | normal =>
    apply Reads.bind (Reads.value _)
    exact fun _ => Reads.done
  | typeError =>
    apply Reads.bind Reads.done
    exact fun _ => Reads.done
  | throwValue =>
    intro s c t
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,bad,_⟩; cases bad
    · rintro ⟨bad,_⟩; cases bad

end JsProof.Test262.AsyncReturnedComposition
