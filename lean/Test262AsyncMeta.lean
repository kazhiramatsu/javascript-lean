import Test262AsyncMetaSyntax
import Test262AsyncMetaLaws
import Test262AsyncMetaProbe

/-!
Bind the checked command relation to the exact script and helper
policy. The extra call gate excludes all request methods and arbitrary
dynamic strings. A dynamic policy explicitly assumes that the host
allows CreateDynamicFunction for the admitted source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open GeneratorMeta (Term Command)
open Values (checked_all)

def safeTerm : Term → Bool
  | .datum _ | .binding _ | .generator none .empty => true
  | .call (.generator none .empty) [] => true
  | .call (.binding name) args | .construct name args => decide (name = ctor) && admitted args
  | .inspect _ e | .field e _ | .has _ e _ => safeTerm e
  | .instanceOf a (.binding name) => decide (name = ctor) && safeTerm a
  | _ => false

def safe : Command → Bool
  | .define _ true .empty => true
  | .declare _ e | .truth e | .verify e .. => safeTerm e
  | .same a b => safeTerm a && safeTerm b
  | .throws (.construct _ [] none) | .throws (.noncallable _) => true
  | _ => false

theorem no_resume (e : Term) (args : List Values.Datum)
    (ok : safeTerm (.call e args) = true) :
    (e = .generator none .empty ∧ args = []) ∨
    (e = .binding ctor ∧ admitted args = true) := by
  cases e with
  | binding x =>
    change (decide (x = ctor) && admitted args) = true at ok
    rw [Bool.and_eq_true] at ok
    exact Or.inr ⟨congrArg Term.binding (of_decide_eq_true ok.1),ok.2⟩
  | generator name b =>
    cases name <;> cases b <;> cases args <;> first | exact Or.inl ⟨rfl,rfl⟩ | cases ok
  | _ => cases ok

def check (p : Program) (policy : Policy) : Bool :=
  p.commands.all safe && p.check policy

theorem check_exact {p : Program} {policy} :
    check p policy = true ↔ (∀ cmd ∈ p.commands, safe cmd = true) ∧ Success p policy := by
  rw [check,Bool.and_eq_true,checked_all,check_iff]

def Pass (policy : Policy) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    (∀ cmd ∈ p.commands, safe cmd = true) ∧ Success p policy

theorem pass {src header body : String} {ts : Tokens} {p : Program} {policy : Policy}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check p policy = true) (strict : Bool) :
    Pass policy strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_exact.mp ok⟩

theorem policy_unique {p : Program} {a b : Policy}
    (x : check p a = true) (y : check p b = true) : a = b :=
  (check_exact.mp x).2.1.symm.trans (check_exact.mp y).2.1

theorem Pass.observed {strict policy effective} (ok : Pass policy strict effective) :
    ∃ ts p es t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.policy = policy ∧ p.observes = true ∧
      GeneratorMeta.Ran (initial policy.helpers) p.commands (es,t) ∧
      es.length = (p.commands.filter Command.observes).length ∧ ObservedLoop t p.loop ∧
      ∀ other, GeneratorMeta.Ran (initial policy.helpers) p.commands other → other = (es,t) := by
  obtain ⟨ts,p,bound,read,_,mode,obs,es,t,ran,count,loop⟩ := ok
  refine ⟨ts,p,es,t,bound,read,mode,obs,ran,count,loop,?_⟩
  intro other h
  exact Option.some.inj ((GeneratorMeta.execute_iff.mpr h).symm.trans
    (GeneratorMeta.execute_iff.mpr ran))

end JsProof.Test262.AsyncMeta
