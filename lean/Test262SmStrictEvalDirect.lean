import Test262SmStrictEvalScope

/-!
Direct eval threads instantiated variable cells into the post-eval typeof. With no trailing observation the eval result is returned, including the empty-to-undefined conversion. The efficient result projection is equivalent to the actual direct call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictBehavior (Row Request Model Verified)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff)
open EvalCells (Store)
open Objects.Compound


def complete (p : Inner) : EvalResult.Completion :=
  if p.inspect then .normal (str "number") else .empty

def returned (p : Inner) : V :=
  if p.inspect then str "number" else .undef

def engine : EvalResult.Engine Inner Store where
  parse s := (analyze inner s).map fun p => .body p.directive p
  eval direct strict p s := do
    guard direct
    let .ready d := EvalCells.gate true direct strict s "x" none | none
    let initialized ← EvalCells.instantiate d s "x" none
    let t ← EvalCells.writeVar initialized d "x" (num p.n)
    pure (complete p,t)

theorem ran (m : Bool) (p : Inner) :
    engine.eval true m p {} = some (complete p,value m p.n) := by
  cases m <;> rfl

theorem invalid_host (q : Query) (s : Store) :
    EvalResult.perform engine false ⟨q.caller,true⟩ (.primitive (.text q.source)) s = none := rfl

theorem nested {q : Query} {p : Inner} (read : Decoded inner q.source p) :
    EvalResult.Performs engine true ⟨q.caller,true⟩ (.primitive (.text q.source))
      {} (.normal (returned p)) (value (q.privateEval p) p.n) := by
  have parse : engine.parse q.source = some (.body p.directive p) := by
    change (analyze inner q.source).map _ = _
    rw [decoded_iff.mpr read];rfl
  have transfer : EvalResult.transfer (complete p) = .normal (returned p) := by
    unfold complete returned
    cases p.inspect <;> rfl
  rw [← transfer]
  exact .complete (text:=q.source) rfl rfl parse (ran _ p)

def answer (q : Query) (p : Inner) :=
  if q.inspectAfter then kind (q.privateEval p) else returned p

def execute (q : Query) : Option (Outcome EvalCells.Memory V) := do
  let p ← analyze inner q.source
  pure (.normal (answer q p),(value (q.privateEval p) p.n).heap)

structure Meaning (q : Query) (p : Inner) (s : Store) : Prop where
  parsed : Decoded inner q.source p
  privateMode : q.privateEval p = true ↔
    (q.outer = true ∨ q.wrapper.getD false = true) ∨ p.directive = true
  direct : EvalResult.Performs engine true ⟨q.caller,true⟩
    (.primitive (.text q.source)) {} (.normal (returned p)) s
  initialized : Bound (q.privateEval p) p.n s
  observed : if q.inspectAfter then TypeOf s EvalCells.inside (answer q p)
    else if p.inspect then TypeOf s (EvalCells.enter true EvalCells.inside) (answer q p)
    else answer q p = .undef

theorem meaning {q : Query} {p} (ok : Decoded inner q.source p) :
    Meaning q p (value (q.privateEval p) p.n) := by
  have v := visible (q.privateEval p) p.n
  refine ⟨ok,private_iff ..,nested ok,v,?_⟩
  unfold answer
  cases q.inspectAfter with
  | true => exact v.outside
  | false =>
    unfold returned
    cases p.inspect with
    | true => exact v.seen
    | false => rfl

theorem execute_iff {q c h} :
    execute q = some (c,h) ↔
      ∃ p s, Meaning q p s ∧ c = .normal (answer q p) ∧ h = s.heap := by
  constructor
  · intro ok
    obtain ⟨p,read,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,meaning (decoded_iff.mp read),rfl,rfl⟩
  · rintro ⟨p,s,ok,rfl,rfl⟩
    have eq := Option.some.inj ((EvalResult.perform_iff.mpr ok.direct).symm.trans
      (EvalResult.perform_iff.mpr (nested ok.parsed)))
    cases (Prod.mk.inj eq).2
    exact repack (decoded_iff.mpr ok.parsed) rfl

end JsProof.Test262.SmStrictEval
