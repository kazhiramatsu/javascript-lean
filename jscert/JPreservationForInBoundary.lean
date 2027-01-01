import JPreservationGlobalLayout

/-!
The Coq syntax includes for-in, but the rule set has a LATER comment
for ES5 §12.6.4 (JsPrettyRules.v 433). JSRef also returns
not_yet_implemented_because for both forms (JsInterpreter.v 2384–2388).
This is absence of a derivation, not a divergent execution. In
particular the generic abort rules cannot secretly execute this head.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out}

open Routing
variable {k : String} {args : List T} {g : Judgment}

theorem uncovered (here : payload g = .node k args) (nonempty : k ≠ "")
    (none : outAt (.node k args) = absent) (missing : candidates k = []) :
    ¬Derives cfg g ∧ ¬Execution.Derives cfg g := by
  have valid : (payload g).tag ≠ "" := by rw [here]; exact nonempty
  have normal : ¬Routing.Bypass (payload g) := Script.Global.quiet (by rw [here]; exact none)
  have impossible {i : Nat} (mem : i ∈ candidates (payload g).tag) : False := by
    rw [here,show (T.node k args).tag = k by rfl,missing] at mem
    cases mem
  constructor
  · rintro ⟨rule,_⟩
    obtain ⟨_,mem,_⟩ := reference_cases rule valid normal
    exact impossible mem
  · rintro ⟨rule,_⟩
    obtain ⟨_,mem,_⟩ := execution_cases rule valid normal
    exact impossible mem

theorem for_in {p : Ext} (tag : p.val = .node "stat_for_in" args) :
    ¬Derives cfg (.stat st cx p o) ∧ ¬Execution.Derives cfg (.stat st cx p o) :=
  uncovered (k := "stat_for_in") (args := args) tag (by decide) rfl (by decide +kernel)

theorem for_in_var {p : Ext} (tag : p.val = .node "stat_for_in_var" args) :
    ¬Derives cfg (.stat st cx p o) ∧ ¬Execution.Derives cfg (.stat st cx p o) :=
  uncovered (k := "stat_for_in_var") (args := args) tag (by decide) rfl (by decide +kernel)

end JsProof.JSCert.Typed.Invariant.ForLoop
