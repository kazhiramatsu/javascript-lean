import Test262DynamicLiteral
import Test262DynamicSourceLoad

/-!
The reserved Test262 module source is supplied by the host. Its value
is an opaque object with no then method. No execution of its payload
is needed. The ordinary expression reader still rejects phased calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSourceObject
open Values (Text)
open DynamicActive (Form Comparison Batch Tasks)
open DynamicSyntax (Tokens)

abbrev Program := DynamicLiteral.Program .source
abbrev decode := DynamicLiteral.decode .source
abbrev Reads := DynamicLiteral.Reads .source

theorem decoded {source p} (strict : Bool) (h : decode source = some p) : Reads strict source p :=
  DynamicLiteral.decoded strict h

theorem step (p : Program) (strict : Bool) (h : p.allowed strict = true) :
    p.script strict = some (p.snapshot strict) := DynamicLiteral.step p strict h

/-- Only this name with no attributes can resolve to the supplied object. -/
def deliver (api : DynamicSource.Host σ) (state : σ) (objectId : Nat)
    (batch : Batch) : Option (Tasks × σ) := do
  let [r] := batch.requests | none
  guard (r.attributes.isEmpty && decide (Modules.Parse.ascii r.name = some "<module source>"))
  let loaded : DynamicSource.Loaded := ⟨{},some (.object objectId)⟩
  let (.fulfill value,next) ← DynamicSource.continueImport api loaded state .source | none
  return (← batch.tasks.settle r.id (.fulfilled value),next)

def resolved (id : Nat) : Tasks :=
  ({} : Tasks).alloc.notify 0 [] (.fulfilled (.object id))

theorem delivers {p : Program} {strict} (ok : p.allowed strict = true)
    (api : DynamicSource.Host σ) (state : σ) (id : Nat) :
    deliver api state id (p.snapshot strict).batch = some (resolved id,state) := by
  have name : Modules.Parse.ascii p.specifier = some "<module source>" := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  unfold deliver
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (true && decide (Modules.Parse.ascii p.specifier = some "<module source>")) = _
    rw [name]; rfl
  rfl

end JsProof.Test262.DynamicSourceObject
