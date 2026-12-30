import Test262HarnessArrayBody

/-!
A negative test must catch a real Test262Error in the caller's realm.
The helper checks the entire diagnostic or both symbol substrings. Its
success flag starts false and must be visible as true after catch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Diagnostic where
  | exactText (text : Text)
  | positions (left right : Text)
  deriving Lean.ToExpr

def includes (s q : Text) : Bool :=
  !(Harness.same (Strings.Search.answer s q .posZero .indexOf) (.number (.ofInt (-1))))

def Diagnostic.accepts (message : Text) : Diagnostic → Bool
  | .exactText t => HarnessSelf.equal (.primitive (.text message)) (.primitive (.text t))
  | .positions x y => includes message x && includes message y

def Diagnostic.mark : Diagnostic → String
  | .exactText _ => "caught"
  | .positions .. => "threw"

def Diagnostic.variable : Diagnostic → String
  | .exactText _ => "error"
  | .positions .. => "err"

def protect (strict : Bool) (d : Diagnostic) (h : World) : Option World :=
  match d with
  | .exactText _ =>
    some {h with extra := {h.extra with lexical := (d.mark,flag false) :: h.extra.lexical}}
  | .positions .. => HarnessSelf.declare strict d.mark (flag false) h

def inspect (strict : Bool) (d : Diagnostic) : TryCatch.Action := fun h => do
  let s ← TryCatch.write strict d.mark (flag true) h
  let error ← TryCatch.fetch strict d.variable s
  let got ← TryCatch.property s error "constructor"
  let want ← TryCatch.fetch strict "Test262Error" s
  guard (HarnessSelf.equal got want)
  let .primitive (.text text) ← TryCatch.property s error "message" | none
  guard (d.accepts text)
  HarnessSelf.normal s

inductive Expect where
  | returns
  | raises
  | examine (d : Diagnostic)
  deriving Lean.ToExpr

def runCaught (strict : Bool) (d : Diagnostic) (text : Text) (s : World) : Option World := do
  let start ← protect strict d s
  let (.normal _,t) ← TryFlow.run .undef (HarnessSelf.failWith text)
    (some (TryCatch.catchAs d.variable (inspect strict d))) none start | none
  guard (decide ((← TryCatch.fetch strict d.mark t) = flag true))
  return {t with extra := s.extra}

def checkOutcome (strict : Bool) (h : World) : Expect → Decision → Option World
  | .returns,.pass => some h
  | .raises,.fail t => do
    let c ← TryCatch.fetch strict "Test262Error" h
    let (.returned .undef,s) ← TryFlow.run .undef (HarnessSelf.failWith t)
      (some (TryCatch.catchAs "thrown" (HarnessSelf.catches strict c []))) none h | none
    return s
  | .examine d,.fail t => runCaught strict d t h
  | _,_ => none

def Examined (strict : Bool) (d : Diagnostic) (text : Text) (s u : World) :=
  ∃ start t v, protect strict d s = some start ∧
    TryFlow.Execution .undef (HarnessSelf.failWith text)
      (some (TryCatch.catchAs d.variable (inspect strict d))) none start (.normal v,t) ∧
    TryCatch.fetch strict d.mark t = some (flag true) ∧ {t with extra := s.extra} = u

theorem caught_sound {strict d text s u} (ok : runCaught strict d text s = some u) :
    Examined strict d text s u := by
  unfold runCaught at ok
  obtain ⟨start,markInit,res⟩ := unpack ok
  obtain ⟨⟨r,t⟩,ran,rest⟩ := unpack res
  cases r <;> try cases rest
  obtain ⟨mark,hit,finish⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack finish
  have set := of_decide_eq_true (guarded yes)
  subst mark
  exact ⟨start,t,_,markInit,TryFlow.run_iff.mp ran,hit,Option.some.inj eq⟩

def Observed (strict : Bool) (h : World) (u : World) : Expect → Decision → Prop
  | .returns,.pass => h = u
  | .raises,.fail text => ∃ c, TryCatch.fetch strict "Test262Error" h = some c ∧
      TryFlow.Execution .undef (HarnessSelf.failWith text)
        (some (TryCatch.catchAs "thrown" (HarnessSelf.catches strict c []))) none h
        (.returned .undef,u)
  | .examine d,.fail text => Examined strict d text h u
  | _,_ => False

theorem observed {strict h expect answer u} (ok : checkOutcome strict h expect answer = some u) :
    Observed strict h u expect answer := by
  cases expect <;> cases answer <;> try cases ok
  · rfl
  · rw [checkOutcome] at ok
    obtain ⟨c,hit,rest⟩ := unpack ok
    obtain ⟨⟨r,t⟩,ran,last⟩ := unpack rest
    cases r <;> try cases last
    rename_i v
    cases v <;> try cases last
    rename_i p
    cases p <;> cases last
    exact ⟨c,hit,TryFlow.run_iff.mp ran⟩
  · exact caught_sound ok

end JsProof.Test262.HarnessArray
