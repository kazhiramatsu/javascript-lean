import FlowAsyncYieldStarHeap

/-! The async iterator method has priority. Nullish fallback reads the
    sync iterator only then. Cache next on acquisition, but look up
    return or throw when a later request actually uses it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)

open AsyncYieldStar (key iteratorKey Method claimed resolutionArgs)

def acquire (s : Setup) (asyncMode : Bool) : Objects.Value → Code Binding
  | .object slot =>
    (call s slot 0 []).bind fun
    | .object id =>
      (get s id (key "next")).bind fun
      | .object next => .done ⟨asyncMode,id,next⟩
      | _ => .blocked "missing next method"
    | _ => .blocked "iterator did not return an object"
  | _ => .blocked "not an iterator method"

def iterator (s : Setup) : Code Binding :=
  (get s 0 (iteratorKey true)).bind fun
  | .primitive .null | .primitive .undef => (get s 0 (iteratorKey false)).bind (acquire s false)
  | method => acquire s true method

def methodAt (s : Setup) (b : Binding) (method : Method) : Code Nat :=
  if method == .next then .done b.next
  else (get s b.receiver (key method.name)).bind fun
    | .object fn => .done fn
    | _ => .blocked "missing delegate method"

def invoke (s : Setup) (b : Binding) (method : Method) (v : Values.Datum) : Code Nat :=
  (methodAt s b method).bind fun fn =>
    (call s fn b.receiver [.primitive v]).bind fun
    | .object id => .done id
    | _ => .blocked "delegate result is not an object"

def thenable (s : Setup) (id fn index : Nat) : Code Nat :=
  (call s fn id (resolutionArgs index)).bind fun _ =>
    data fun d => fetch (claimed d.heap.extra.resolved (30+index)) fun result =>
      (get s result (key "then")).bind fun
      | .primitive .undef => .done result
      | _ => .blocked "recursive thenable"

variable {m : System} {d : Data}

theorem acquire_exact (s : Setup) (asyncMode : Bool) (fn : Objects.Value) :
    Touches m (acquire s asyncMode fn) d (AsyncYieldStar.acquire s d.heap asyncMode fn) := by
  cases fn with
  | object slot =>
    dsimp only [acquire,AsyncYieldStar.acquire]
    apply Touches.bind (call_exact _ _ _ _)
    intro it t
    cases it with
    | object id =>
      apply Touches.bind (get_exact _ _ _)
      intro result u
      cases result <;> first | exact Touches.done | exact Touches.fail
    | _ => exact Touches.fail
  | _ => exact Touches.fail

theorem iterator_exact (s : Setup) :
    Touches m (iterator s) d (AsyncYieldStar.obtain s d.heap) := by
  unfold iterator AsyncYieldStar.obtain
  apply Touches.bind (get_exact _ _ _)
  intro method t
  cases method with
  | primitive v =>
    cases v with
    | undef | null =>
      apply Touches.bind (get_exact _ _ _)
      exact fun _ _ => acquire_exact _ _ _
    | _ => exact acquire_exact s true _
  | _ => exact acquire_exact s true _

theorem method_exact (s : Setup) (b : Binding) (method : Method) :
    Touches m (methodAt s b method) d (AsyncYieldStar.methodAt s d.heap b method) := by
  unfold methodAt AsyncYieldStar.methodAt
  cases (method == .next)
  · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    apply Touches.bind (get_exact _ _ _)
    intro fn t
    cases fn <;> first | exact Touches.done | exact Touches.fail
  · exact Touches.done

theorem invoke_exact (s : Setup) (b : Binding) (method : Method) (v : Values.Datum) :
    Touches m (invoke s b method v) d (AsyncYieldStar.invoke s d.heap b method v) := by
  unfold invoke AsyncYieldStar.invoke
  apply Touches.bind (method_exact _ _ _)
  intro fn t
  apply Touches.bind (call_exact _ _ _ _)
  intro result u
  cases result <;> first | exact Touches.done | exact Touches.fail

theorem thenable_exact (s : Setup) (id fn index : Nat) :
    Touches m (thenable s id fn index) d (AsyncYieldStar.thenableJob s d.heap id fn index) := by
  unfold thenable AsyncYieldStar.thenableJob
  apply Touches.bind (call_exact _ _ _ _)
  intro v t
  apply Touches.data
  apply Touches.fetch
  intro result
  apply Touches.bind (get_exact _ _ _)
  intro answer u
  cases answer with
  | primitive a => cases a <;> first | exact Touches.done | exact Touches.fail
  | _ => exact Touches.fail

end JsProof.Test262.AsyncYieldStarComposition
