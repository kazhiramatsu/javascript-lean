import JPreservationBridgeForRead
import JPreservationForBinding

/-!
One boolean variable controls the loop. Flow erases the location of
the declaration: the parser must distinguish a bare var before the
leading value from a declaration in the initializer. Keep that choice
in the spelling and in the ES5 AST, including the order of statements.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

structure Counter where
  name : String
  valid : Values.Text.Representable (GeneratorMeta.ascii name)
  inside : Bool
  enter : Bool
  prior : Constant
  body : Segment
  progress : body.mark.mode ≠ .stop

def Counter.key (p : Counter) := units (GeneratorMeta.ascii p.name)
theorem Counter.named (p : Counter) : Name p.key := ⟨_,rfl,p.valid⟩
def Counter.label (p : Counter) : E .t_string := ⟨p.key,p.named.typed⟩

def Counter.finish (p : Counter) : Mark :=
  if p.enter then ⟨.ordinary,p.body.mark.value,p.body.mark.safe⟩ else blank

theorem Counter.normal (p : Counter) : p.finish.mode = .ordinary := by
  unfold finish
  split <;> rfl

def Counter.old (p : Counter) := p.finish.value.getD p.prior.value
def Counter.modern (p : Counter) := p.finish.value.getD .undef

def Counter.update (p : Counter) : Completions.Flow.Mutation :=
  if p.enter then .assign p.name (.bool false) else .none

def Counter.statement (p : Counter) : Statement :=
  .loop (.assign p.name (.bool p.enter)) (.variable p.name) p.update (.block p.body.items)

def Counter.flow (p : Counter) : Completions.Flow.Script :=
  ⟨[p.name],.none,.block [.value p.prior.value,p.statement]⟩

def Counter.spelling (p : Counter) : List Lexeme :=
  (if p.inside then [] else [.word "var",.word p.name,.semi]) ++
  [p.prior.token,.semi,.word "for",.lp] ++
  (if p.inside then [.word "var"] else []) ++
  [.word p.name,.eq,(Constant.boolean p.enter).token,.semi,.word p.name,.semi] ++
  (if p.enter then [.word p.name,.eq,.word "false"] else []) ++
  [.rp,.lc] ++ p.body.words ++ [.rc]

def Counter.bare (p : Counter) := T.node "stat_var_decl" [ls [Local.bare p.key]]

def Counter.change (p : Counter) :=
  if p.enter then present (ForLoop.store p.key false) else absent

def Counter.term (p : Counter) (labs : T) :=
  let cond := present (Local.identifier p.key)
  let body := Sequence.block p.body.terms
  if p.inside then
    T.node "stat_for_var" [labs,Local.initializedList p.key (ForLoop.boolean p.enter),
      cond,p.change,body]
  else
    T.node "stat_for" [labs,present (ForLoop.store p.key p.enter),cond,p.change,body]

def Counter.items (p : Counter) (labs : T) :=
  (if p.inside then [] else [p.bare]) ++ [Series.evaluate p.prior.term,p.term labs]

def Counter.raw (p : Counter) := p.items nilV
def Counter.code (p : Counter) := p.items Loop.plain

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
