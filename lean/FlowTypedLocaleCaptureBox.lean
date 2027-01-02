import FlowTypedLocaleTagFile
import FlowCallbackReceiver
import Test262TypedLocaleCapture

/-! In strict mode preserve the primitive. Otherwise allocate the
wrapper before saving this, and later recover its own recorded slot
through an ordinary valueOf call with zero arguments. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleCaptureComposition
open TypedLocaleCapture
open Objects (Heap Object)
open Objects.TypedArrays (Element)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory)
open Flow.Linear (Code machine effect)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedLocaleCapture.Program} {e : Element} {f : Factory} {a b : Snapshot}
  {x y : V} {strict : Bool} {h t : Memory}
open Flow.Linear (fetch require require_eq)
open Flow.CallbackReceiver (bind trace_iff)

def unbox (fn self : V) (args : List V) : Code Memory (Objects.Completion V) :=
  require args.isEmpty <| match self with
  | .object i => .read fun h =>
    fetch (slot i h.extra) fun v => fetch (proto v) fun parent =>
      require (fn = .object (parent+2)) (.done (Objects.Completion.normal v))
  | _ => .blocked "not a wrapper"

theorem unbox_eq (fn self : V) (args : List V) (h : Memory) :
    effect (unbox fn self args) h = conversion.call h fn self args := by
  cases args with
  | cons => rfl
  | nil =>
    cases self with
    | primitive | symbol => rfl
    | object i =>
      change effect (fetch (slot i h.extra) fun v => fetch (proto v) fun parent =>
        require (fn = .object (parent+2)) (.done (Objects.Completion.normal v))) h =
          (slot i h.extra >>= fun v => proto v >>= fun parent =>
            (guard (fn = .object (parent+2)) : Option Unit) >>= fun _ => some (Objects.Completion.normal v,h))
      cases slot i h.extra with
      | none => rfl
      | some v =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases proto v with
        | none => rfl
        | some parent => exact require_eq _ _ _

def unboxing : Flow.Coercion.Methods Log Empty Empty where
  get i k := .read fun h => TypedIntrinsic.read (fun _ _ _ u => (.typeError,u)) i k h.nodes.length
  callable := conversion.callable
  call := unbox

theorem casts : Flow.Coercion.Models machine unboxing conversion := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h out t
    exact Flow.Runs.read_iff.trans (Flow.OrdinaryAccess.get_iff
      (TypedIntrinsic.dispatches _) i k (.object i) h.nodes.length)
  · intro fn self args h out t
    rw [Flow.Linear.runs_iff]
    exact (congrArg (· = some (out,t)) (unbox_eq fn self args h)).to_iff

def cast (x : V) := Flow.Coercion.run unboxing Symbols.Constant.toPrimitive.id (some .number) x

theorem cast_iff : Trace (cast x) h (.normal y) h ↔ Cast h x y :=
  Flow.VM.execution_iff.trans (Flow.Coercion.converts casts)

def Captured (strict : Bool) (x y : V) :=
  ∃ h t, Trace (bind box 5 strict x) start (kept strict 0 x) h ∧
    Trace (bind box 5 strict y) h (kept strict 1 y) t ∧
    Trace (cast (kept strict 0 x)) t (.normal x) t ∧
    Trace (cast (kept strict 1 y)) t (.normal y) t

theorem different (x y : V) : kept false 0 x ≠ kept false 1 y :=
  fun bad => fresh (Objects.Value.object.inj bad)

theorem unwrapped (x : V) (i : Nat) : kept true i x = x := rfl

end JsProof.Test262.TypedLocaleCaptureComposition
