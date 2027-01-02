import FlowStrictCallerRun
import FlowCallbackReceiver
import Test262CallerPolicy

/-!
Build the active frames from outermost to innermost on the stack.
Direct and indirect eval do not become function callers. A generated
function contributes its own strictness. A tail-position call can
remove its wrapper. No strictness mark propagates through an already
defined sloppy function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

def push (site : Site) (strict : Bool) : Code Stack Unit :=
  .read fun stack => .write (⟨site,strict⟩ :: stack) (.done ())

def wrapper (keep : Bool) : Code Stack Unit :=
  if keep then push .wrapper true else .done ()

def bridge (strict : Bool) : Via → Code Stack Unit
  | .named => push .named strict
  | .function construct =>
    (wrapper (strict && !construct)).bind fun _ =>
      push (.generated construct) ((SourceKind.function construct).strict strict .returnF)
  | .eval | .dispatch .. => wrapper strict

theorem bridge_eq (strict) (v : Via) (s : Stack) :
    store (bridge strict v) s = some (v.frames strict ++ s) := by
  cases v with
  | function make => cases strict <;> cases make <;> rfl
  | _ => cases strict <;> rfl

def build : Form → Code Stack Unit
  | .inactive _ | .evaluate _ => .done ()
  | .active head made => push (.fn head made) (localStrict false true)
  | .dynamic made => push (.generated made) ((SourceKind.function made).strict false .strictCall)
  | .pair outer inner explicit =>
    let enclosing := localStrict false (!explicit)
    (push (.outer outer) enclosing).bind fun _ =>
      push (.fn inner false) (localStrict enclosing explicit)
  | .accessor _ value => push (.accessor value) (localStrict false true)
  | .through v => (bridge false v).bind fun _ => push (.fn .declaration false) true
  | .alternate _ => push (.fn .declaration false) true
  | .wrapper v => (bridge true v).bind fun _ => push (.fn .declaration false) false

theorem build_eq (form : Form) (s : Stack) :
    store (build form) s = some (form.frames ++ s) := by
  cases form with
  | through v | wrapper v =>
    rw [build,store_then,bridge_eq];rfl
  | _ => rfl

theorem prepared (form : Form) : Trace (build form) [] () form.frames := by
  rw [Trace,store_trace,build_eq,List.append_nil]

def answer (pol : Policy) (kind : CallerPolicy.Kind) : Code Stack Answer :=
  .read fun stack =>
    match pol,kind with
    | .active,.sloppy =>
      match stack with
      | [] => .done .hidden
      | f::_ => if f.strict then .done .hidden else .done .disclosed
    | .opaque,.sloppy => .done .opaque
    | _,_ => .done .exception

theorem answer_eq (pol kind stack) :
    effect (answer pol kind) stack = some (Policy.query pol kind stack,stack) := by
  cases pol <;> cases kind <;> try rfl
  cases stack with
  | nil => rfl
  | cons a rest => cases a with | mk site strict => cases strict <;> rfl

theorem hidden (pol kind site tail) :
    ¬ Trace (answer pol kind) (⟨site,true⟩::tail) .disclosed (⟨site,true⟩::tail) := by
  rw [Trace,trace_iff,answer_eq]
  intro shows
  exact CallerPolicy.strict_hidden pol kind _ _ rfl (Prod.mk.inj (Option.some.inj shows)).1

end JsProof.Test262.CallerPolicyComposition
