import FlowObjectAccept
import Test262Descriptor

/-!
Evaluate each operand on Flow's stack. Only leaves without subexpressions
and the final heap operations are lifted directly. A throw interrupts its
enclosing expression and keeps the heap of the failing operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

abbrev Code := Flow.Plan Store Empty Unit
abbrev Runtime := Flow.System Store Empty Unit
abbrev Computation := Flow.ObjectEffect.Code State Empty Unit V
abbrev Evaluator := Flow.ObjectEffect.Operation State V
abbrev expansion : Flow.Expansion Store Empty Unit := Empty.elim
abbrev isolated : Runtime := Flow.plain expansion

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}

def transform (part : Computation) (f : V → V) : Computation :=
  part.bind fun c => .read fun h =>
    let mapped := (Objects.Outcome.map f (c,h))
    .write mapped.2 (.done mapped.1)

theorem transform_matches {part : Computation} {run : Evaluator}
    (ok : Implements sys part run) (f : V → V) :
    Implements sys (transform part f)
      (fun s => do let v ← run s; return Objects.Outcome.map f v) := by
  intro s c u
  have eq : Runs sys (transform part f) s c u ↔ (run s).map (Outcome.map f) = some (c,u) :=
    Flow.ObjectEffect.map ok (Outcome.map f)
  rw [eq]
  dsimp only
  cases run s <;> rfl

def expr : DescriptorScripts.Expr → Computation
  | .field prior key rhs =>
    next (expr prior) fun obj => next (expr rhs) fun v =>
      lift fun h => extendLiteral h obj key v
  | .member obj key =>
    next (expr obj) fun target => next (expr key) fun k =>
      lift fun h => readValue h target k
  | .apply op obj key attrs =>
    next (expr obj) fun target => next (expr key) fun k =>
      next (expr attrs) fun arg => lift fun h => operation h target k arg op
  | .typeOf v =>
    next (expr v) fun x => .read fun h =>
      .done (.normal (.primitive (.text (Assignments.ascii (typeofValue h x)))))
  | .negative v => transform (expr v) fun x => boolean (!Objects.Properties.truthy x)
  | .logicalAnd left right =>
    next (expr left) fun x => if Objects.Properties.truthy x then expr right
      else .done (.normal x)
  | .equal negate left right =>
    next (expr left) fun a => transform (expr right) fun b => boolean (strictEq a b != negate)
  | .scalar x => lift fun h => eval h (.scalar x)
  | .instance x => lift fun h => construct h x
  | .call x => lift fun h => callNamed h x
  | .name x => lift fun h => eval h (.name x)
  | .iteratorSymbol => lift fun h => eval h .iteratorSymbol
  | .arrayValues => lift fun h => eval h .arrayValues
  | .symbol => lift fun h => eval h .symbol
  | .opaque => lift fun h => some (wrap h)
  | .boxed x => lift fun h => eval h (.boxed x)
  | .errorBox message => lift fun h => some (errorValue h message)
  | .array items => lift fun h => array h items
  | .actuals items => lift fun h => eval h (.actuals items)
  | .closure body => lift fun h => some (closure h body)
  | .literal => lift fun h => some (allocate h normalObject)

theorem expr_matches (e : DescriptorScripts.Expr) : Implements sys (expr e) (fun h => eval h e) := by
  induction e with
  | field prior key rhs a b =>
    exact Flow.ObjectEffect.chain a fun obj =>
      Flow.ObjectEffect.chain b fun v => Flow.ObjectEffect.atomic (fun h => extendLiteral h obj key v)
  | member obj key a b =>
    exact Flow.ObjectEffect.chain a fun target =>
      Flow.ObjectEffect.chain b fun k => Flow.ObjectEffect.atomic (fun h => readValue h target k)
  | apply op obj key attrs a b c =>
    exact Flow.ObjectEffect.chain a fun target => Flow.ObjectEffect.chain b fun k =>
      Flow.ObjectEffect.chain c fun arg => Flow.ObjectEffect.atomic (fun h => operation h target k arg op)
  | typeOf v ih =>
    have read (x : V) : Implements sys (.read fun h =>
        .done (.normal (.primitive (.text (Assignments.ascii (typeofValue h x)))) : Objects.Completion V))
        (fun h => some (.normal (.primitive (.text (Assignments.ascii (typeofValue h x)))),h)) := by
      intro s c u
      rw [Runs.read_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
    intro s c t
    exact Flow.ObjectEffect.chain ih read
  | negative v ih => exact transform_matches ih _
  | logicalAnd left right a b =>
    have branch (x : V) : Implements sys
        (if Objects.Properties.truthy x then expr right else .done (.normal x))
        (fun h => if Objects.Properties.truthy x then eval h right else some (.normal x,h)) := by
      cases test : Objects.Properties.truthy x with
      | false => exact Implements.done _
      | true => exact b
    intro s c t
    exact Flow.ObjectEffect.chain a branch
  | equal negate left right a b =>
    exact Flow.ObjectEffect.chain a fun x => transform_matches b fun y => boolean (strictEq x y != negate)
  | _ => exact Flow.ObjectEffect.atomic _

theorem expr_iff : Runs sys (expr e) h result t ↔ eval h e = some (result,t) :=
  expr_matches e

theorem expr_trace : Flow.VM.Trace expansion (Flow.VM.start (expr e) h)
    (Flow.VM.start (.done result) t) ↔ eval h e = some (result,t) :=
  Flow.VM.execution_iff.trans expr_iff

end JsProof.Test262.Descriptors
