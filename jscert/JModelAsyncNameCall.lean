import JModelGeneratorCell
import JModelAsyncNameJobs

/-!
Compile the lexical operation to a reusable report. It records the
counter at the call and the returned value or thrown TypeError. The
client uses the report at entry, delayed to next for a generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncName
open Test262 Flow.Linear AsyncMachine
open AsyncNamedScope (Environment Site Exit Data Report named)
open LexicalInitComposition (assign_eq)

variable {A W : Type}

def invoke (strict : Bool) (site : Site) (self rhs : A) (outer : Environment A) :
    Code Nat (Exit A) :=
  (emit fun n => ((),n+1)).bind fun _ =>
  (LexicalInitComposition.assign strict rhs (named site self outer)).bind fun result =>
    match result.1 with
    | .typeError => .done .threwTypeError
    | _ => (CaptureCell.read result.2).bind fun v => .done (.returned v)

theorem invoke_effect (strict : Bool) (site : Site) (self rhs : A)
    (outer : Environment A) (previous : Nat) :
    effect (invoke strict site self rhs outer) previous =
      some ((if strict then .threwTypeError else .returned self),previous+1) := by
  simp only [invoke,sequence,emit_effect,Option.bind_eq_bind,Option.bind_some,
    assign_eq,AsyncNamedScope.immutable,Option.map_some]
  cases strict with
  | true => rfl
  | false =>
    change effect ((CaptureCell.read (named site self outer)).bind
      fun v => Flow.Plan.done (Exit.returned v)) (previous+1) = _
    rw [sequence,CaptureCell.read_effect,AsyncNamedScope.get_name]
    rfl

theorem invoke_iff {strict : Bool} {site : Site} {self rhs : A} {outer : Environment A}
    {previous next : Nat} {result : Exit A} :
    Ends (invoke strict site self rhs outer) previous result next ↔
      AsyncNamedScope.invoke strict site self rhs outer previous = some (next,result) := by
  rw [relation,runs_iff,invoke_effect,AsyncNamedScope.invoke_exact]
  constructor <;> intro h <;> cases h <;> rfl

def Called (w : W) (strict : Bool) (site : Site) (r : Report) :=
  Ends (Cell.right.embed (invoke strict site Data.self Data.one [])) (w,0) r.2 (w,r.1)

theorem called {w : W} {strict : Bool} {site : Site} {r : Report} :
    Called w strict site r ↔ AsyncNamedScope.perform strict site = some r := by
  rw [Called,preserved,and_iff_right rfl,invoke_iff]
  rfl

end JsProof.JSCert.Registered.AsyncName
