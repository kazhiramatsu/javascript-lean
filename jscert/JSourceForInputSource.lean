import JSourceForFlowSyntax

/-! The module entry has one named argument. The guard reads that argument on every turn. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

def GuardInput.source (jump : Bool) :=
  "export function spin(x) { for (; x;) {" ++ (if jump then " continue;" else "") ++ " } }"

def GuardInput.request (jump : Bool) : Request :=
  .iterate (.ident "x") (ParsedFor.body jump) (some (.lit .undef))

def GuardInput.program (jump : Bool) : Flow.Module :=
  [⟨"spin",["x"],true,[.forLoop (.ident "x") (.lit .undef) (ParsedFor.body jump)]⟩]

theorem GuardInput.parsed (jump : Bool) :
    Flow.parse (GuardInput.source jump) = .ok (GuardInput.program jump) := by
  cases jump <;> kernel_rfl

def GuardInput.actual (args : List Val) : Val := args.head?.getD .undef

def GuardInput.realm (m : Flow.Module) (args : List Val) : Flow.World :=
  ⟨(Flow.Module.initial m).heap,[Env.params ["x"] args],.undef⟩

def GuardInput.afterTest (m : Flow.Module) (jump b : Bool) : Action Val :=
  if !b then Act.pure .undef
  else (exec m (ParsedFor.body jump)).bind fun
    | .ok _ | .error .nextLoop =>
      loopTail m (.ident "x") (ParsedFor.body jump) (some (.lit .undef))
    | .error .breakLoop => Act.pure .undef
    | .error e => Act.stop e

theorem GuardInput.advance {A : Type} (jump : Bool) (args : List Val)
    (stack : VM.Stack Flow.World Request Reply A Reply) :
    let m := GuardInput.program jump
    let s := GuardInput.realm m args
    VM.step (expand m) (.active (expand m (GuardInput.request jump)) s stack) =
      .more (.active (GuardInput.afterTest m jump (truth (GuardInput.actual args))) s stack) := by
  intro m s
  cases args <;> rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.parsed
#print axioms JsProof.JSCert.Source.GuardInput.advance
