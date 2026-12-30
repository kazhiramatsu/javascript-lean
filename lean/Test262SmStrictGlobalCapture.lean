import Test262SmStrictGlobalAssignment
import ObjectDefineOwn

/-!
Lookup skips the strict closure frame and enters the captured with environment. Check @@unscopables before retaining the reference. Assignments and all four updates propagate TypeError before any write to y.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGlobal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Objects.Compound.Env (Context Record Resolves resolve_iff)
open SmStrictSyntax (analyze Shape Decoded decoded_iff directive)


open Objects.Compound (chain)
open Objects.Compound.Env (visible read resolve write)
open JsProof.Test262.Compound.ArithmeticNumber (sum)

-- Object literals here inherit an Object.prototype projection with
-- no relevant properties. The symbol for @@unscopables is distinct
-- from every string key even when the string spells "unscopables".
def fresh : Object :=
  {prototype:=some 2,properties:=[(key "x",.fresh (num 1)),(key "y",.fresh (num 1))]}

def lock : Properties.Fields := {writable:=some false}
def locked : Object :=
  {prototype:=some 2,properties:=[
    (key "x",.data (num 1) false true true),(key "y",.fresh (num 1))]}

def realm (v : V) : H := ⟨[global v,locked,{}],()⟩
def chainOfScopes : List Record := [.frame 0,.object 1 true,.frame 2,.frame 1,.object 0 false]
def x := WithEval.context Unit "x" true
def y := WithEval.context Unit "y" true

theorem factory_result : Properties.Applied fresh (key "x") lock locked ∧
    locked.own (key "x") = some (.data (num 1) false true true) ∧
    locked.own (key "y") = some (.data (num 1) true true true) :=
  ⟨Properties.define_iff.mp rfl,rfl,rfl⟩

structure Resolved (v : V) : Prop where
  visibleX : visible x (realm v) 1 = some (.normal true,realm v)
  retained : Resolves x (realm v) chainOfScopes (.normal (some (.object 1 true)),realm v)
  value : read x (realm v) (some (.object 1 true)) =
    some (.normal (.object 1 true,num 1),realm v)
  immutable : ∀ a, write x (realm v) (.object 1 true) a = some (.typeError,realm v)
  untouched : (realm v).node 1 = some locked

theorem resolves (v : V) : Resolved v :=
  ⟨rfl,resolve_iff.mp rfl,rfl,fun _ => rfl,rfl⟩

def writeTo (c : Context Unit) (n : Nat) :=
  Assignment.Env.actions c 0 chainOfScopes (fun h _ => some (.normal (num n),h))

def updating : Objects.Update.Actions Unit (Option Record) Record :=
  ⟨fun h => resolve x h chainOfScopes,read x,SmStrictWrites.arithmetic,sum,write x⟩

def firstStep (a : Action) (h : H) :=
  match a with
  | .assignments n k => chain (Assignment.run (writeTo x n) h) fun _ t =>
      Assignment.run (writeTo y k) t
  | .update op => Objects.Update.run updating op h

inductive Stops (h : H) : Action → Prop where
  | assignments : Assignment.Executes (writeTo x n) h (.typeError,h) →
      Stops h (.assignments n k)
  | update : Objects.Update.Executes updating op h (.typeError,h) →
      Stops h (.update op)

theorem stops (v : V) (a : Action) : Stops (realm v) a := by
  cases a with
  | assignments n k => exact .assignments (Assignment.run_iff.mp rfl)
  | update op =>
    obtain ⟨d,p⟩ := op
    refine .update (Objects.Update.run_iff.mp ?_)
    cases d <;> rfl

theorem propagated {h a} (stop : Stops h a) :
    firstStep a h = some (.typeError,h) := by
  cases stop with
  | assignments hit =>
    rw [firstStep,Assignment.run_iff.mpr hit]
    rfl
  | update hit => exact Objects.Update.run_iff.mpr hit

theorem y_would_change (v : V) :
    ∃ t, Assignment.Executes (writeTo y 2) (realm v) (.normal (num 2),t) ∧
      ∃ o, t.node 1 = some o ∧ o.own (key "y") = some (.fresh (num 2)) := by
  let o := locked.put (key "y") (.fresh (num 2))
  exact ⟨⟨[global v,o,{}],()⟩,Assignment.run_iff.mp rfl,o,rfl,rfl⟩

end JsProof.Test262.SmStrictGlobal
