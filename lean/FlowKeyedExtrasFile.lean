import FlowKeyedExtrasWeak
import FlowKeyedExtrasOrder

/-!
The source selects one of four experiments. Keep the exact helper and
dynamic-code profile, the original strict-mode source binding, and the
single-request host assumption in the generated-function branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedExtrasComposition
open Values Objects Flow.Linear KeyedExtras
open GeneratorMeta (V key guarded unpack repack)
open KeyedRequest (State Cmd)
open KeyedTable (Leaf)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {host : Host} {site : Site} {ctor : Creation}
  {fn : V} {code rest : List KeyedExtras.Action} {p : KeyedExtras.Program}
  {use : Use} {strict : Bool}


def program : KeyedExtras.Program → Query.Op Unit
  | .order a => order a
  | .capture a => capture a
  | .functionCalls code => forms code
  | .invalid a => invalid a

theorem program_eq : Query.eval (program p) = runProgram p := by
  cases p with
  | order => exact order_eq _
  | capture => exact capture_eq _
  | functionCalls => exact forms_eq
  | invalid => exact invalid_eq _

theorem program_iff : Trace (program p) () () () ↔ Satisfied p := by
  rw [Trace,Query.trace]
  cases p with
  | order => rw [program,order_eq,KeyedExtras.order_iff,Satisfied]
  | capture => rw [program,capture_eq,KeyedExtras.capture_iff,Satisfied]
  | functionCalls => exact forms_iff
  | invalid => exact invalid_iff

def File (use : Use) (p : KeyedExtras.Program) :=
  p.modeFor = use ∧ Trace (program p) () () ()

theorem file_iff : File use p ↔ Passed use p :=
  and_congr_right fun _ => program_iff

theorem accept_iff : p.accept use = true ↔ File use p := by
  rw [Program.accept,Bool.and_eq_true_iff,decide_eq_true_eq,File,Trace,Query.trace,program_eq]
  apply and_congr_right;intro _
  cases runProgram p with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some v => cases v;exact ⟨fun _ => rfl,fun _ => rfl⟩

def Pass (use : Use) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedExtras.lexAll strict effective ts ∧
    KeyedExtras.parse ts = some p ∧ File use p

theorem pass_iff {src : String} : Pass use strict src ↔ KeyedExtras.Pass use strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} {ts : KeyedExtras.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedExtras.lexAll body = .ok ts) (read : KeyedExtras.parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedExtras.lexAll bind comment lex mode,read,accept_iff.mp checked⟩

end JsProof.Test262.KeyedExtrasComposition
