import JModelGeneratorInvocation
import FlowObjectAssignment
import Test262GeneratorAwait

/-!
Keep reference resolution and PutValue on opposite sides of the RHS.
The two write policies below concern the assignment operation only.
The source grammar separately excludes the strict implicit-write Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open GeneratorMeta (V key)
open LiteralMethod (initial globalId)

abbrev Task := Code GeneratorAwait.World
abbrev Result := Objects.Completion V

def assign (strict : Bool) (name : String) (v : V) : Task Result :=
  Flow.ObjectEffect.store (write strict name v) fun _ => .done (.normal v)

variable {strict : Bool} {name : String} {v : V} {s t : GeneratorAwait.World} {r : Result}

theorem assigned : Ends (assign strict name v) s r t ↔
    Objects.Assignment.Executes (write strict name v) s (r,t) := by
  rw [relation]
  exact Flow.ObjectEffect.assignment_iff fun _ => Flow.Effect.Implements.done _

theorem sloppy_put (x : V) : Ends (assign false "yield" x) initial (.normal x) (inserted x) ∧
    LiteralMethod.own (inserted x) globalId (key "yield") =
      some (.data x true true true) := ⟨assigned.mpr (creates x),(loose x).2⟩

theorem strict_put (x : V) :
    let fault := (ctx true "yield").referenceError initial
    Ends (assign true "yield" x) initial (.throwValue fault.1) fault.2 := by
  apply assigned.mpr
  apply Objects.Assignment.run_iff.mp
  apply Objects.Assignment.Env.strict_missing (t := initial) (u := initial)
    (v := x) _ rfl rfl rfl
  exact Objects.Compound.Env.resolve_iff.mp rfl

theorem declared_put (mode : Bool) (x : V) :
    Ends (assign mode "await" x) declared (.normal x)
      (declared.setNode globalId (object "await" x false)) :=
  assigned.mpr (permanent mode x)

def normal : Result → Task Unit
  | .normal _ => .done ()
  | _ => .blocked "global assignment threw"

def put (strict : Bool) (name : String) (v : V) : Task Unit :=
  (assign strict name v).bind normal

theorem put_iff : Ends (put strict name v) s () t ↔
    GeneratorAwait.set strict name v s = some t := by
  rw [put,AsyncMachine.bind,GeneratorAwait.set]
  constructor
  · rintro ⟨result,u,step,tail⟩
    rw [Objects.Assignment.run_iff.mpr (assigned.mp step)]
    cases result with
    | normal => cases relation.mp tail; rfl
    | _ => cases relation.mp tail
  · intro h
    obtain ⟨⟨result,u⟩,step,last⟩ := GeneratorMeta.unpack h
    cases result with
    | normal =>
      cases last
      exact ⟨_,_,assigned.mpr (Objects.Assignment.run_iff.mp step),relation.mpr .done⟩
    | _ => cases last

end JsProof.JSCert.Registered.AwaitBinding
