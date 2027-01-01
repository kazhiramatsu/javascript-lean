import FlowLinearIsolate
import Test262DynamicOptionDispatch

/-!
Separate ToString, Get(options, "with"), enumeration, and validation
of the resulting entries. Each operation receives the previous heap,
including all recorded accessor and proxy effects. A supported abrupt
completion returns a rejection with the original value preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

abbrev Plan := Code DynamicOption.Heap DynamicOption.Action

def snapshot (r : DynamicOption.Action × DynamicOption.Heap) : DynamicOption.Outcome :=
  (r.1,r.2.extra)

def result (x : Plan) (s : DynamicOption.Heap) := (effect x s).map snapshot

def failed (err : Objects.Value) : Plan :=
  insist (decide (err = thrown)) (.done (.reject .original))

theorem failed_eq (err : Objects.Value) (h : DynamicOption.Heap) :
    result (failed err) h = refused err h := by
  by_cases b : err = thrown
  · rw [failed,show decide (err = thrown) = true from decide_eq_true b,refused,
        show (guard (f := Option) (err = thrown)) = some () from by rw [guard,ite_eq_left b]; rfl]
    rfl
  · rw [failed,show decide (err = thrown) = false from decide_eq_false b,refused,
        show (guard (f := Option) (err = thrown)) = none from by rw [guard,ite_eq_right b]; rfl]
    rfl

def validate (name : Values.Text) (id : Nat) : Plan :=
  .read fun h => fetch (unpack h id) fun xs =>
    fetch (attributes name h xs) fun out => .done out.1

theorem attributes_log {name : Values.Text} {h : DynamicOption.Heap}
    {xs : List Entry} {out : DynamicOption.Outcome} (ok : attributes name h xs = some out) :
    out.2 = h.extra := by
  match xs with
  | [] => cases ok; rfl
  | _ :: _ :: _ =>
    rw [attributes] at ok
    · cases ok
    · intro e; cases e
    · intro _ _ e; cases e
    · intro _ e; cases e
  | [(k,v)] =>
    cases v with
    | primitive d =>
      cases d with
      | text t =>
        rw [attributes] at ok
        obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
        cases ok; rfl
      | _ => cases ok; rfl
    | _ => cases ok; rfl

theorem validate_eq (name : Values.Text) (id : Nat) (h : DynamicOption.Heap) :
    result (validate name id) h = (unpack h id >>= attributes name h) := by
  rw [result,validate,effect]
  rcases unpack h id with _|xs
  · rfl
  · dsimp only [Bind.bind,Option.bind,fetch]
    rcases hit : attributes name h xs with _|⟨act,log⟩
    · rfl
    · have eq : log = h.extra := attributes_log hit
      cases eq; rfl

def finish (name : Values.Text) (trace : Objects.Enumerate.Trace Log) : Plan :=
  .write trace.heap <| match trace.result with
    | .throwValue err => failed err
    | .normal id => validate name id
    | .typeError => .blocked "unsupported enumeration"

theorem finish_eq (name : Values.Text) (trace : Objects.Enumerate.Trace Log)
    (s : DynamicOption.Heap) : result (finish name trace) s = finishEntries name trace := by
  rw [result,finish,effect,finishEntries]
  cases trace.result with
  | throwValue e => exact failed_eq e _
  | normal id => exact validate_eq name id _
  | typeError => rfl

def afterRead (o : Options) (name : Values.Text)
    (out : Objects.Outcome Log Objects.Value) : Plan :=
  .write out.2 <| match out.1 with
    | .throwValue e => failed e
    | .typeError => .blocked "unsupported options read"
    | .normal (.primitive .undef) => .done (.request name [])
    | .normal (.object i) => .read fun h => fetch (entries o h i) (finish name)
    | .normal _ => .done (.reject .withType)

theorem afterRead_eq (o : Options) (name : Values.Text)
    (out : Objects.Outcome Log Objects.Value) (s : DynamicOption.Heap) :
    result (afterRead o name out) s = afterGet o name out := by
  obtain ⟨answer,h⟩ := out
  cases answer with
  | throwValue e => exact failed_eq e _
  | typeError => rfl
  | normal v =>
    cases v with
    | object i =>
      rw [result,afterRead,effect,effect,afterGet]
      rcases entries o h i with _|trace
      · rfl
      · exact finish_eq _ trace h
    | primitive d => cases d <;> rfl
    | _ => rfl

end JsProof.Test262.DynamicOptionComposition
