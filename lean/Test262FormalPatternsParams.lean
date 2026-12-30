import Test262GeneratorArityFormals
import Test262BindingRead
import Test262FunctionNewRealm

/-!
ExpectedArgumentCount treats one binding pattern as one parameter. Only a parameter-level initializer or the start of the rest binding can stop the count. Function calls and evaluation of defaults never occur in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

/-- The syntax checker consumes the entire recursive pattern. Retain
its root form and bound names for declaration instantiation. -/
inductive Head where
  | id (x : String)
  | array (xs : List String)
  | object (xs : List String)
  deriving Repr, Lean.ToExpr

def Head.bound : Head → List String
  | .id x => [x]
  | .array xs | .object xs => xs

def Head.toRest : Head → GeneratorArity.Pattern
  | .id x => .single x
  | .array xs => .array xs
  | .object xs => .object xs

structure Single where
  binding : Head
  init : Option Defaults.Initializer
  deriving Repr, Lean.ToExpr

def Single.project (x : Single) : Defaults.Formal :=
  ⟨match x.binding with | .id name => name | _ => "",x.init⟩

structure Params where
  ordinary : List Single
  rest : Option Head
  deriving Repr, Lean.ToExpr

def Params.names (ps : Params) :=
  ps.ordinary.flatMap (fun v => v.binding.bound) ++ (ps.rest.map Head.bound).getD []

def Params.valid (ps : Params) :=
  Destructuring.Read.distinct ps.names

def Params.project (ps : Params) : GeneratorArity.Formals :=
  ⟨ps.ordinary.map Single.project,ps.rest.map Head.toRest⟩

def Params.count (ps : Params) := Defaults.arity ps.project.ordinary

def Params.signature (ps : Params) (kind : GeneratorArity.Kind) (asyncFn : Bool) :
    GeneratorArity.Signature := ⟨kind,asyncFn,none,ps.project⟩

theorem counted (ps : Params) : GeneratorArity.Expected ps.project ps.count :=
  GeneratorArity.counted _

theorem top_default (head : Head) (x : Defaults.Initializer) (rest : Params) :
    Params.count ⟨⟨head,some x⟩::rest.ordinary,rest.rest⟩ = 0 := rfl

theorem ordinary (head : Head) (rest : Params) :
    Params.count ⟨⟨head,none⟩::rest.ordinary,rest.rest⟩ = rest.count + 1 := rfl

theorem same_rest (ps : Params) (tail : Option Head) :
    ({ps with rest := tail} : Params).count = ps.count := rfl

theorem one (head : Head) (tail : Option Head) :
    Params.count ⟨[⟨head,none⟩],tail⟩ = 1 := rfl

theorem descriptor (ps : Params) (kind : GeneratorArity.Kind) (asyncFn : Bool) :
    ((ps.signature kind asyncFn).project.slots [] .data).own (key "length") =
      some (.data (num ps.count) false false true) :=
  GeneratorArity.descriptor (sig:=ps.signature kind asyncFn) (counted ps) []

structure Query where
  kind : GeneratorArity.Kind
  asyncFn : Bool
  params : Params
  expected : Nat
  deriving Repr, Lean.ToExpr

def Query.check (q : Query) :=
  q.params.valid && decide (q.params.count = q.expected)

def Query.closure (q : Query) :=
  (q.params.signature q.kind q.asyncFn).project.slots [] .data

def Query.Read (q : Query) :=
  ∀ h : Store, let (i,t) := h.allocate q.closure
    h.node i = none ∧ t.node i = some q.closure ∧
    Get deny t i (key "length") (.object i) 1 (.normal (num q.expected),t)

def Query.Ran (q : Query) :=
  q.params.valid = true ∧ GeneratorArity.Expected q.params.project q.expected ∧
  q.closure.own (key "length") = some (.data (num q.expected) false false true) ∧
  q.Read

theorem query {q : Query} (ok : q.check = true) : q.Ran := by
  obtain ⟨valid,eq⟩ := Bool.and_eq_true_iff.mp ok
  have countedAs : q.params.count = q.expected := of_decide_eq_true eq
  have own := descriptor q.params q.kind q.asyncFn
  rw [countedAs] at own
  exact ⟨valid,GeneratorArity.count_iff.mpr countedAs,own,
    fun h => ⟨h.allocate_fresh q.closure,h.node_allocate q.closure,
      ⟨_,.own (h.node_allocate q.closure) own,.data⟩⟩⟩

end JsProof.Test262.FormalPatterns
