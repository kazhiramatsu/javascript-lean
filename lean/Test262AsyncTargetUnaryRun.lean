import Test262AsyncTargetUnarySpelling

/-!
Read operators in source order and apply them inside out. new.target is always a value for delete. Callable functions have typeof function and use the established NaN conversion for unary arithmetic. Other operations go through the shared primitive rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncTargetUnary
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open JsProof.Values (Text Number Datum)
open DynamicUnary (Operator)

def unary (op : Operator) (n : Number) (v : V) : Option V := do
  match op,v with
  | .delete,_ => return .primitive (.flag true)
  | .typeof,.object 5 => return GeneratorMeta.str "function"
  | .positive,.object 5 | .negative,.object 5 | .invert,.object 5 =>
    return .primitive (← DynamicUnary.simple (.primitive (.number n)) op)
  | _,_ => return .primitive (← DynamicUnary.simple v op)

def eval (n : Number) (input : V) : List Lexeme → Option V
  | [] => some input
  | o::ops => do
    let op ← DynamicUnary.operator o
    let inner ← eval n input ops
    unary op n inner

inductive Evaluates (n : Number) (input : V) : List Lexeme → V → Prop where
  | endValue : Evaluates n input [] input
  | apply : DynamicUnary.operator tok = some op → Evaluates n input tail inner →
    unary op n inner = some v → Evaluates n input (tok::tail) v

theorem eval_iff {ops : List Lexeme} : eval n input ops = some v ↔ Evaluates n input ops v := by
  constructor
  · induction ops generalizing v with
    | nil => intro ok; cases ok; exact .endValue
    | cons o tail ih =>
      intro ok
      obtain ⟨op,read,ok⟩ := unpack ok
      obtain ⟨inner,seen,applied⟩ := unpack ok
      exact .apply read (ih seen) applied
  · intro proof
    induction proof with
    | endValue => rfl
    | apply read _ applied ih => exact repack read (repack ih applied)

theorem from_function {s : Text} (spell : Spelling s) (opsList : List Lexeme) :
    ∃ n, Strings.toNumber (ops s) entered fn = some (.normal n,entered) ∧
      ∀ v, eval .nan fn opsList = some v ↔ Evaluates n fn opsList v :=
  ⟨.nan,(converted spell).2.2.2.2.2.2,fun _ => eval_iff⟩

theorem deleting (strict : Bool) (h : CallTarget.Store) (v : V) (n : Number) :
    unary .delete n v = some (.primitive (.flag true)) ∧
    DynamicUnary.applyOp strict h .delete (.value v) = some (DynamicUnary.scalar (.flag true),h) :=
  ⟨rfl,DynamicUnary.delete_value ..⟩

structure Probe where
  viaNew : Bool
  ops : List Lexeme
  expected : Datum
  deriving Repr, Lean.ToExpr

def Probe.input (p : Probe) : V := if p.viaNew then fn else .undef
def Probe.check (p : Probe) := decide (eval .nan p.input p.ops = some (.primitive p.expected))

def bareHeap := (created.allocate {prototype := some 0}).2

def entry (strict : Bool) (p : Probe) (self : ObjectId) :=
  if p.viaNew then CallTarget.enter 5 5 [] (some self)
  else CallTarget.call 6 strict 5 .absent []

def perform (strict : Bool) (p : Probe) : FunctionNew.Base.Body Unit := fun self h => do
  let input ← CallTarget.getNewTarget [some (entry strict p self)]
  let out ← eval .nan input p.ops
  guard (out = .primitive p.expected)
  return (.normal .undef,h)

def Probe.Ran (strict : Bool) (p : Probe) :=
  let h := if p.viaNew then entered else bareHeap
  created.node 5 = some (FunctionNew.ordinaryFunction "" 0 4) ∧
  CallTarget.getNewTarget [some (entry strict p 6)] = some p.input ∧
  Evaluates .nan p.input p.ops (.primitive p.expected) ∧
  perform strict p 6 h = some (.normal .undef,h) ∧
  if p.viaNew then
    FunctionNew.Base.Constructed deny (perform strict p) 0 5 6 created
      (.normal (.object 6),entered) ∧ entered.node 6 = some (FunctionNew.Base.fresh 0 (.object 4))
  else (entry strict p 6).newTarget = none

theorem invoked (strict : Bool) {p : Probe} (ok : p.check = true) : p.Ran strict := by
  have read : CallTarget.getNewTarget [some (entry strict p 6)] = some p.input := by
    unfold entry Probe.input
    cases p.viaNew <;> rfl
  have eq := of_decide_eq_true ok
  have execute (h : CallTarget.Store) : perform strict p 6 h = some (.normal .undef,h) := by
    have gate : guard (f := Option) (Objects.Value.primitive p.expected = .primitive p.expected) =
        some () := by unfold guard;rw [ite_eq_left rfl];rfl
    exact repack read (repack eq (repack gate rfl))
  refine ⟨rfl,read,eval_iff.mp eq,execute _,?_⟩
  split
  · exact ⟨FunctionNew.Base.returned_primitive (get_iff.mpr rfl) rfl (execute _),rfl⟩
  · next no =>
    unfold entry
    rw [ite_eq_right no]
    rfl

def checked : List Probe → Bool
  | [] => true
  | p::ps => p.check && checked ps

theorem ran (strict : Bool) (ok : checked ps = true) :
    ∀ p ∈ ps, Probe.Ran strict p := by
  induction ps with
  | nil => intro p h;cases h
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro q seen
    cases seen with
    | head => exact invoked strict first
    | tail _ tail => exact ih rest q tail

end JsProof.Test262.AsyncTargetUnary
