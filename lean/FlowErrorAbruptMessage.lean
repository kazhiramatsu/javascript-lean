import FlowErrorTextRun
import FlowClassOrdinaryBuild
import Test262ErrorAbrupt

/-!
A message conversion that raises leaves the allocated instance in the
heap. The private message definition reads only the post-conversion heap.
The continuation installing a cause is not entered after a conversion
failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorTextComposition (Operation)

def initMessage {S : Type} (methods : Objects.Strings.Ops S) (obj : ObjectId) (value : V) :
    Operation S Unit :=
  if value = .undef then .done (.normal ())
  else next (ErrorTextComposition.convert methods value) fun msg => .read fun w =>
    fetch (w.node obj) fun o =>
      insist o.extensible <| insist (o.own messageKey).isNone <|
        .write (w.setNode obj (o.put messageKey (.data (text msg) true false true)))
          (.done (.normal ()))

theorem init_eq {S : Type} (methods : Objects.Strings.Ops S) (obj : ObjectId) (value : V)
    (w : Heap S) :
    effect (initMessage methods obj value) w = ErrorAbrupt.initMessage methods w obj value := by
  rw [initMessage,ErrorAbrupt.initMessage]
  by_cases missing : value = .undef
  · rw [ite_eq_left missing,ite_eq_left missing]; rfl
  rw [ite_eq_right missing,ite_eq_right missing,next,sequence,ErrorTextComposition.convert_eq]
  apply continue_eq
  rintro ⟨result,w⟩
  cases result with
  | normal msg =>
    dsimp only [Flow.ObjectEffect.continueWith,Objects.Outcome.bind,effect]
    apply lookup_eq
    intro o
    rw [test]; apply continue_eq
    intro _
    exact test ..
  | _ => rfl

theorem stop {S : Type} {w u : Heap S} {methods : Objects.Strings.Ops S} {e : V}
    (present : v ≠ .undef)
    (fail : Trace (ErrorTextComposition.convert methods v) w (.throwValue e) u)
    (cause : Unit → Operation S Unit) :
    Trace (next (initMessage methods i v) cause) w (.throwValue e) u := by
  rw [Trace,trace_iff,next,sequence,init_eq]
  rw [Trace,trace_iff,ErrorTextComposition.convert_eq] at fail
  rw [ErrorAbrupt.initMessage,ite_eq_right present,fail]; rfl

def constructor (f : ErrorFamily.Family) (value : V) : Operation Unit V :=
  .read fun w =>
    (AnnexIteration.read quiet f.ctor (varKey "prototype") (.object f.ctor) w.nodes.length).bind fun
      | .normal (.object proto) =>
        (fresh (ErrorRender.make proto none)).bind fun obj =>
          next (initMessage (ops quiet) obj value) fun _ => .done (.normal (.object obj))
      | _ => .blocked "native Error requires an object prototype"

theorem constructor_eq (f : ErrorFamily.Family) (value : V) (w : Store) :
    effect (constructor f value) w = ErrorAbrupt.constructor w f value := by
  rw [constructor,effect,sequence,AnnexIteration.read_eq,ErrorAbrupt.constructor]
  apply continue_eq
  rintro ⟨result,a⟩
  cases result with
  | normal x =>
    cases x with
    | object proto =>
      dsimp only
      rw [sequence,fresh,effect,effect,effect]
      dsimp only [Bind.bind,Option.bind]
      rw [next,sequence,init_eq]
      rcases ErrorAbrupt.initMessage (ops quiet) (a.allocate (ErrorRender.make proto none)).2
        (a.allocate (ErrorRender.make proto none)).1 value with _|⟨c,u⟩
      · rfl
      · cases c <;> rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.ErrorAbruptComposition
