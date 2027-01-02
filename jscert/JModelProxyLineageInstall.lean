import JModelProxyLineageSetup

/-! The target and handler identities in the result are the ones
allocated by this run, rather than fresh witnesses chosen afterwards. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyHierarchy
open Objects (ObjectId)
open Test262.ProxyPrototype (Action World Event Response called)
open Test262.ProxyPrototype.LinkFlow (Code Finished)
open Test262.ProxyLineage (Prepared Walked prepare Verified)
open Test262.GeneratorMeta (flag)
open Flow.Linear (machine sequence)
open Flow (Runs)
variable {s t : World} {a : Prepared} {i goal n : Nat}
open Test262.ProxyPrototype.LinkFlow
open Flow.Linear (effect emit emit_effect)
open Test262.ProxyLineage (body)
open Test262.ProxyCall (dataObject)

theorem installation (p : Script) : Agrees (setup p) {} (prepare p) := by
  rw [setup,prepare]
  apply command (reserved _ _)
  intro s
  rw [Agrees,sequence,emit_effect]
  cases site : (if p.array then s.emptyArray else s.object dataObject) with
  | mk obj u =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply command (assigned false p.receiver obj u)
    intro t
    rw [Agrees,sequence,register,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply command (assigned false _ _ _)
    intro u
    rw [Agrees,sequence,add,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply pair (wrap_effect _ _ _)
    intro v t
    apply command (assigned false _ _ _)
    intro w
    apply query (identity_effect _ _ _)
    intro receiver
    apply query (identity_effect _ _ _)
    intro id
    rfl

theorem setup_iff {p : Script} :
    Runs machine (setup p) {} a a.world ↔ prepare p = some a := by
  rw [Flow.Linear.runs_iff,installation p]
  cases prepare p with
  | none => constructor <;> intro bad <;> cases bad
  | some b =>
    constructor
    · intro out; exact congrArg some (Prod.mk.inj (Option.some.inj out)).1
    · intro ok; cases ok; rfl

end JsProof.JSCert.Registered.ProxyHierarchy
