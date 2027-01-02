import FlowClassRecompileCommit

/-! Thread the exact post-conversion state into the next operand. The
    second conversion is not attempted after an abrupt first conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Recompile
open Objects
open Objects.RegExpRecompile
open Values (Text)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (machine effect sequence fetch Cell)
variable {α S : Type}
variable {port : Port α S} {r : Runtime α S}

def string (port : Port α S) : Objects.Value → Code α S (Objects.Completion Text)
  | .primitive .undef => .done (.normal [])
  | .primitive (.text s) => .done (.normal s)
  | .symbol _ => .done .typeError
  | other => port.convert other

theorem string_iff (ok : Models port r) (v) :
    Effect.Implements machine (string port v) (fun m => input r m v) := by
  intro m a t
  rcases v with (_|_|_|_|_|_)|_|_ <;>
    first | exact Effect.Implements.done _ | exact ok.convert _

def convertThen (port : Port α S) (v : Objects.Value) (k : Text → Code α S Exit) : Code α S Exit :=
  (string port v).bind fun
  | .normal s => k s
  | .typeError => .done .typeError
  | .throwValue x => .done (.raised x)

theorem follows (ok : Models port r) {v m k a t}
    {step : Text → Memory α S → Reply α S → Prop}
    (next : ∀ {s w b u}, Runs machine (k s) w b u ↔ step s w (b,u)) :
    Runs machine (convertThen port v k) m a t ↔ Follows (input r m v) step (a,t) := by
  rw [convertThen,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,called,later⟩
    have seen := (string_iff ok v).mp called
    cases out with
    | normal s => exact .normal seen (next.mp later)
    | typeError => cases later;exact .error seen
    | throwValue => cases later;exact .raised seen
  intro hit
  cases hit with
  | normal seen later => exact ⟨_,_,(string_iff ok v).mpr seen,next.mpr later⟩
  | raised seen => exact ⟨_,_,(string_iff ok v).mpr seen,.done⟩
  | error seen => exact ⟨_,_,(string_iff ok v).mpr seen,.done⟩

def operands (port : Port α S) (r : Runtime α S) (i : ObjectId) (p f : Objects.Value) :=
  convertThen port p fun s => convertThen port f (checkSyntax port r i s)

theorem operands_iff (ok : Models port r) {m i p f a t} :
    Runs machine (operands port r i p f) m a t ↔ Follows (input r m p) (fun s h =>
      Follows (input r h f) (fun flags t => Finished r t i s flags)) (a,t) :=
  follows ok (follows ok (checkSyntax_iff ok))

end JsProof.Flow.Recompile
