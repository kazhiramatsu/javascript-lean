import FlowErrorTextRun
import FlowClassOrdinarySet
import Test262ErrorRender

/-!
Expose normal object operations while keeping their actual heaps.
Failure to return an object prototype, normal field value or successful
write blocks these particular assertions. The shared method operation
also represents the other exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorRenderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey)
open ErrorRender (V Store text initial make Input Assertion noGetters)
open GlobalVisibility (ascii varKey)
open Values (Text)
abbrev Methods := Objects.Strings.Ops (List ObjectId)
abbrev Calls := Objects.Calls (List ObjectId)
variable {h t : Store} {call : Calls} {op : Methods} {v : V}
  {i : ObjectId} {x : Input} {a : Assertion} {k : Key} {n : Nat}

def normal {S A : Type} (source : Code S (Objects.Completion A)) : Code S A :=
  source.bind fun
    | .normal a => .done a
    | _ => .blocked "expected normal completion"

theorem normal_iff {S A : Type} {p : Code S (Objects.Completion A)}
    {s u : S} {r : A} : Trace (normal p) s r u ↔ Trace p s (.normal r) u := by
  rw [normal,bind_iff]
  constructor
  · rintro ⟨c,w,run,last⟩
    cases c with
    | normal =>
      obtain ⟨rfl,rfl⟩ := done_iff.mp last
      exact run
    | _ => rw [Trace,trace_iff] at last; cases last
  · intro run; exact ⟨_,_,run,done_iff.mpr ⟨rfl,rfl⟩⟩

def read (dispatch : Calls) (obj : ObjectId) (key : Key) (fuel : Nat) : Code Store V :=
  normal (AnnexIteration.read dispatch obj key (.object obj) fuel)

theorem read_iff : Trace (read call i k n) h v t ↔
    Objects.Get call h i k (.object i) n (.normal v,t) :=
  normal_iff.trans AnnexIteration.read_iff

def render (methods : Methods) (dispatch : Calls) (obj : ObjectId) : Code Store V :=
  normal (ErrorTextComposition.invoke methods dispatch (.object obj))

theorem render_iff : Trace (render op call i) h v t ↔
    Objects.ErrorText.Invoked op call h (.object i) (.normal v,t) :=
  normal_iff.trans ErrorTextComposition.invoke_iff

def put (dispatch : Calls) (obj : ObjectId) (key : Key) (value : V) (fuel : Nat) :
    Code Store Unit :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire dispatch) obj key value (.object obj) fuel).bind fun
    | .normal true => .done ()
    | _ => .blocked "expected successful ordinary property assignment"

theorem put_iff : Trace (put call i k v n) h () t ↔
    Objects.Set call h i k v (.object i) n (.normal true,t) := by
  rw [Trace,trace_iff,put,sequence,implementation_eq
    (Flow.OrdinaryAccess.set_iff (AnnexIteration.models call) ..),Objects.set_iff]
  rcases Objects.set call h i k v (.object i) n with _|⟨status,_⟩
  · exact ⟨(fun a => nomatch a),fun a => nomatch a⟩
  · cases status with
    | normal b =>
      cases b with
      | true => exact ⟨fun a => by cases a; rfl,fun a => by cases a; rfl⟩
      | false => exact ⟨(fun a => nomatch a),fun a => nomatch a⟩
    | _ => exact ⟨(fun a => nomatch a),fun a => nomatch a⟩

def create (dispatch : Calls) (construct : Bool) (msg : Option Text) : Code Store ObjectId :=
  let ctor := (if construct then some 4 else none).getD 4
  (AnnexIteration.read dispatch ctor (varKey "prototype") (.object ctor) 1).bind fun
    | .normal (.object proto) => .read fun w =>
      let (j,u) := w.allocate (make proto msg)
      .write {u with extra := j :: w.extra} (.done j)
    | _ => .blocked "Error constructor has no object prototype"

theorem create_eq (dispatch : Calls) (construct : Bool) (msg : Option Text) (w : Store) :
    effect (create dispatch construct msg) w = ErrorRender.create dispatch w construct msg := by
  rw [create,ErrorRender.create]
  dsimp only
  rw [sequence,AnnexIteration.read_eq]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal val => cases val <;> rfl
  | _ => rfl

theorem create_iff {construct : Bool} {msg : Option Text} :
    Trace (create call construct msg) h i t ↔
      ErrorRender.create call h construct msg = some (i,t) := by
  rw [Trace,trace_iff,create_eq]

end JsProof.Test262.ErrorRenderComposition
