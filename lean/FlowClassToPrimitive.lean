import FlowObjectEffect
import ObjectToPrimitive

/-! OrdinaryToPrimitive. Each lookup, callability check and invocation
    uses the resulting heap of the previous step. Both missing methods
    and methods returning an object continue to the next key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Coercion
open Objects (Heap ObjectId Key Outcome SymbolId)
open Objects.Conversion (Operations Hint candidate finish)
open ObjectEffect (Code lift atomic chain next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  get : ObjectId → Key → Code S Q R Objects.Value
  callable : Heap S → Objects.Value → Bool
  call : Objects.Value → Objects.Value → List Objects.Value → Code S Q R Objects.Value

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Operations S) : Prop where
  get : ∀ id k, Implements sys (m.get id k) (fun h => ops.get h id k)
  callable : ∀ h v, m.callable h v = ops.callable h v
  call : ∀ fn self args, Implements sys (m.call fn self args) (fun h => ops.call h fn self args)

def methods (ops : Operations S) : Methods S Q R where
  get id k := lift (fun h => ops.get h id k)
  callable := ops.callable
  call fn self args := lift (fun h => ops.call h fn self args)

theorem models (sys : System (Heap S) Q R) (ops : Operations S) :
    Models sys (methods ops) ops :=
  ⟨fun _ _ => atomic _,fun _ _ => rfl,fun _ _ _ => atomic _⟩

variable {m : Methods S Q R} {ops : Operations S}

def transform {A B : Type} (code : Code S Q R A)
    (f : Outcome S A → Outcome S B) : Code S Q R B :=
  code.bind fun status => .read fun h =>
    let out := f (status,h)
    .write out.2 (.done out.1)

def attempt (m : Methods S Q R) (id : ObjectId) (k : Key) :
    Code S Q R (Option Objects.Value) :=
  next (m.get id k) fun fn =>
  .read fun h =>
    if m.callable h fn then
      transform (m.call fn (.object id) []) (Outcome.map candidate)
    else .done (.normal none)

theorem attempt_iff (ok : Models sys m ops) (id k) :
    Implements sys (attempt m id k) (fun h => Objects.Conversion.attempt ops h id k) := by
  unfold attempt Objects.Conversion.attempt
  apply chain (ok.get id k)
  intro fn h out t
  rw [Runs.read_iff,ok.callable]
  dsimp only
  cases ops.callable h fn
  · exact Implements.done (Objects.Completion.normal (none : Option Objects.Value))
  · exact ObjectEffect.map (ok.call fn (.object id) []) (Outcome.map candidate)

def ordinary (m : Methods S Q R) (id : ObjectId) (hint : Hint) : Code S Q R Objects.Value :=
  (attempt m id hint.first).bind fun
    | .normal none => transform (attempt m id hint.second) finish
    | .normal (some v) => .done (.normal v)
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)

theorem ordinary_iff (ok : Models sys m ops) (id hint) :
    Implements sys (ordinary m id hint) (fun h => Objects.Conversion.ordinary ops h id hint) := by
  intro h r t
  dsimp only
  rw [ordinary,Runs.bind_iff,Objects.Conversion.ordinary]
  constructor
  · rintro ⟨status,u,first,last⟩
    have eq := (attempt_iff ok id hint.first).mp first
    dsimp only at eq
    rw [eq]
    rcases status with ⟨_|v⟩|_|_
    · exact (ObjectEffect.map (attempt_iff ok id hint.second) finish).mp last
    all_goals cases last; rfl
  · intro ran
    cases avail : Objects.Conversion.attempt ops h id hint.first with
    | none => rw [avail] at ran; cases ran
    | some result =>
      rcases result with ⟨status,u⟩
      rw [avail] at ran
      refine ⟨_,_,(attempt_iff ok id hint.first).mpr avail,?_⟩
      rcases status with ⟨_|v⟩|_|_
      · exact (ObjectEffect.map (attempt_iff ok id hint.second) finish).mpr ran
      all_goals cases ran; exact .done

end JsProof.Flow.Coercion
