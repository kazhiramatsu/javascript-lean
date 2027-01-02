import JModelImmutableMachine
import Test262Uint8Immutable

/-!
The ValidateUint8Array gate checks the element kind, then protection.
No byte length, index or string argument is inspected on denial. A
mutable receiver hands control to the continuation even when detached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableUint8Gate
open Objects
open Objects.TypedArrays.Immutable (World)
open Test262 Test262.Uint8Immutable
open ByteConversions (Column)
open TypedImmutableGate (slots full)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S A : Type} {table : TypedArrays.Slots} {x : Objects.Value} {s t : S}
  {kind : Uint8Immutable.Kind} {args : List Objects.Value} {w u : World} {r : Objects.Completion A}

def check (table : TypedArrays.Slots) (x : Objects.Value) : Code (World × S) Entry :=
  .read fun _ => match TypedArrays.read table x with
    | none => .done .brand
    | some (_,view) =>
      if view.element = TypedArrays.Element.uint8 then
        .read fun (w,_) => if w.locked view.buffer then .done .immutable else .done .next
      else .done .brand

theorem checked :
    effect (check table x) (w,s) = some (Uint8Immutable.enter table w x,w,s) := by
  rw [check,effect,Uint8Immutable.enter]
  cases TypedArrays.read table x with
  | none => rfl
  | some pair =>
    obtain ⟨i,v⟩ := pair
    dsimp only
    by_cases yes : v.element = TypedArrays.Element.uint8
    · rw [ite_eq_left yes,ite_eq_left yes,effect]
      cases w.locked v.buffer <;> rfl
    · rw [ite_eq_right yes,ite_eq_right yes]; rfl

abbrev Resume (S A : Type) :=
  Uint8Guard.Method → Objects.Value → List Objects.Value → Code (World × S) (Objects.Completion A)

def call (kind : Uint8Immutable.Kind) (table : TypedArrays.Slots) (x : Objects.Value)
    (args : List Objects.Value) (resume : Resume S A) : Code (World × S) (Objects.Completion A) :=
  (check table x).bind fun
    | .next => resume kind.method x args
    | _ => .done .typeError

def lift (resume : Uint8Immutable.Continuation S A) : Resume S A :=
  fun m v args => .action (fun (b,z) => some (resume m v args b z)) "Uint8Array conversion"

theorem call_iff {resume : Uint8Immutable.Continuation S A} :
    Ends (call kind table x args (lift resume)) (w,s) r (u,t) ↔
      Uint8Immutable.invoke kind table x args resume w s = (r,u,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,call,Flow.Linear.sequence,checked,
    Uint8Immutable.invoke]
  cases Uint8Immutable.enter table w x with
  | next =>
    change effect (lift resume kind.method x args) (w,s) = _ ↔ _
    rw [lift,Flow.Linear.action,Option.some.injEq]
  | _ => exact (Option.some.injEq _ _).to_iff

theorem quiet (h : Uint8Immutable.enter table w x = .immutable) (kind : Uint8Immutable.Kind)
    (args : List Objects.Value) (resume : Resume S A) (s : S) :
    Ends (call kind table x args resume) (w,s) .typeError (w,s) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,call,Flow.Linear.sequence,checked,h]
  rfl

theorem mutable_path (h : Uint8Immutable.enter table w x = .next) {resume : Resume S A} :
    Ends (call kind table x args resume) (w,s) r (u,t) ↔
      Ends (resume kind.method x args) (w,s) r (u,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,call,Flow.Linear.sequence,checked,h,
    AsyncMachine.relation,Flow.Linear.runs_iff]
  rfl

end JsProof.JSCert.Registered.ImmutableUint8Gate
