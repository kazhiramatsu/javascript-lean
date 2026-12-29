import Test262Uint8GuardOptions

/-!
Only the internal TypedArrayName is needed for the brand gate. Read options first and validate buffer length against the resulting state. A wrong string or receiver does not reach the getters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

structure Realm (S : Type) where
  slots : TypedArrays.Slots
  observe : Heap S → TypedArrays.Observe
  call : Calls S
  fuel : Nat

structure Ready where
  config : Config
  view : Option TypedArrays.Witness
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type} (e : Realm S) (m : Method) (receiver input opts : Objects.Value)
  (h : Heap S)

def settle (h' : Heap S) : Objects.Completion Config → Objects.Completion Ready
  | .typeError => .typeError
  | .throwValue v => .throwValue v
  | .normal config =>
    if m.factory then .normal ⟨config,none⟩
    else match TypedArrays.validate e.slots (e.observe h') receiver with
      | .normal w => .normal ⟨config,some w⟩
      | .typeError => .typeError
      | .throwValue v => .throwValue v

def prepare : Option (Objects.Outcome S Ready) :=
  if accepts m e.slots receiver input then do
    let (result,k) ← options m e.call e.fuel opts h
    pure (settle e m receiver k result,k)
  else some (.typeError,h)

inductive Prepared : Objects.Outcome S Ready → Prop where
  | rejected : accepts m e.slots receiver input = false →
      Prepared (.typeError,h)
  | checked : accepts m e.slots receiver input = true →
      options m e.call e.fuel opts h = some (r,t) →
      Prepared (settle e m receiver t r,t)

theorem prepare_iff :
    prepare e m receiver input opts h = some out ↔ Prepared e m receiver input opts h out := by
  rw [prepare]
  constructor
  · intro ok
    split at ok
    next yes =>
      obtain ⟨⟨r,t⟩,read,finish⟩ := GeneratorMeta.unpack ok
      cases finish
      exact .checked yes read
    next no => cases ok; exact .rejected (Bool.eq_false_iff.mpr no)
  · intro ok
    cases ok with
    | rejected no => rw [no]; rfl
    | checked yes read => rw [ite_eq_left yes,read]; rfl

theorem wrong_brand (needs : m.factory = false) (wrong : brand e.slots receiver = false) :
    prepare e m receiver input opts h = some (.typeError,h) := by
  apply (prepare_iff _ _ _ _ _ _).mpr
  apply Prepared.rejected
  rw [accepts,needs,wrong]
  rfl

theorem no_coercion (needs : m.decoding = true) (wrong : textInput input = false) :
    prepare e m receiver input opts h = some (.typeError,h) := by
  apply (prepare_iff _ _ _ _ _ _).mpr
  apply Prepared.rejected
  rw [accepts,needs,wrong]
  exact Bool.and_false _

theorem after_read (admitInput : accepts m e.slots receiver input = true)
    (read : options m e.call e.fuel opts h = some (r,t)) :
    prepare e m receiver input opts h = some (settle e m receiver t r,t) :=
  (prepare_iff _ _ _ _ _ _).mpr (.checked admitInput read)

theorem after_throw (admitInput : accepts m e.slots receiver input = true)
    (read : options m e.call e.fuel opts h = some (.throwValue v,t)) :
    prepare e m receiver input opts h = some (.throwValue v,t) :=
  after_read _ _ _ _ _ _ admitInput read

theorem after_detach (instanceCall : m.factory = false)
    (admitInput : accepts m e.slots receiver input = true)
    (read : options m e.call e.fuel opts h = some (.normal c,t))
    (invalid : TypedArrays.validate e.slots (e.observe t) receiver = .typeError) :
    prepare e m receiver input opts h = some (.typeError,t) := by
  rw [after_read _ _ _ _ _ _ admitInput read,settle,instanceCall,invalid]
  rfl

theorem ignored (other : Objects.Value) (factory : m.factory = true) :
    prepare e m receiver input opts h = prepare e m other input opts h := by
  have same (r : Objects.Completion Config) (k) :
      settle e m receiver k r = settle e m other k r := by
    cases r with
    | typeError | throwValue => rfl
    | normal => rw [settle,settle,ite_eq_left factory,ite_eq_left factory]
  rw [prepare,prepare,accepts,accepts,factory,Bool.true_or,Bool.true_or]
  split
  · cases options m e.call e.fuel opts h with
    | none => rfl
    | some result =>
      obtain ⟨r,k⟩ := result
      exact congrArg (fun v => some (v,k)) (same r k)
  · rfl

end JsProof.Test262.Uint8Guard
