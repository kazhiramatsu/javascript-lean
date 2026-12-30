import Test262SmStrictGlobalAssignment
import Test262SmStrictSyntaxCompile

/-!
The three pairs are obligations for actual helper requests. Missing names use direct eval on a shared global, local var declarations use a fresh predicate frame each time, and parsesSuccessfully only constructs a Function.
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


open SmStrictSyntax (block identity)
open EvalResult (Performs)

def Pair.code (p : Pair) (strict : Bool) := if strict then directive ++ p.source else p.source
def Pair.expected (p : Pair) (strict : Bool) := if strict then p.first else p.second

def Subject.action : Subject → Bool → Test
  | .missing,true => .reference
  | .compiled,_ => .compile
  | _,_ => .normal

def Subject.body : Subject → Text → Text
  | .compiled => block
  | _ => id

def readOne (sub : Subject) (p : Pair) (m : Bool) : Option Nat := do
  let (directiveFlag,n) ← analyze (operand sub) (sub.body (p.code m))
  guard (directiveFlag = m ∧ p.expected m = sub.action m)
  pure n

def ReadOne (sub : Subject) (p : Pair) (m : Bool) (n : Nat) :=
  Decoded (operand sub) (sub.body (p.code m)) (m,n) ∧ p.expected m = sub.action m

theorem read_iff {sub p m n} : readOne sub p m = some n ↔ ReadOne sub p m n := by
  constructor
  · intro hit
    obtain ⟨⟨b,k⟩,read,hit⟩ := unpack hit
    obtain ⟨_,allow,result⟩ := unpack hit
    obtain ⟨rfl,g⟩ := ScopeEval.allowed allow
    cases result
    exact ⟨decoded_iff.mp read,g⟩
  · rintro ⟨read,goal⟩
    refine repack (decoded_iff.mpr read) (repack (x:=()) ?_ rfl)
    change guard (m = m ∧ p.expected m = sub.action m) = some ()
    rw [guard,ite_eq_left (And.intro rfl goal)];rfl

def both (s : Subject) (p : Pair) := do
  let n ← readOne s p true
  let k ← readOne s p false
  guard (n = k)
  pure n

def ReadBoth (s : Subject) (p : Pair) (n : Nat) :=
  ReadOne s p true n ∧ ReadOne s p false n

theorem pair_iff {s p n} : both s p = some n ↔ ReadBoth s p n := by
  constructor
  · intro hit
    obtain ⟨_,a,hit⟩ := unpack hit
    obtain ⟨_,b,hit⟩ := unpack hit
    obtain ⟨_,g,result⟩ := unpack hit
    cases ScopeEval.allowed g
    cases result
    exact ⟨read_iff.mp a,read_iff.mp b⟩
  · rintro ⟨a,b⟩
    refine repack (read_iff.mpr a) (repack (read_iff.mpr b) (repack (x:=()) ?_ rfl))
    change guard (n = n) = some ()
    rw [guard,ite_eq_left rfl];rfl

def decode (s : Subject) (input : Text) : Option (EvalResult.Decoded Nat) :=
  (analyze (operand s) input).map fun (b,n) => .body b n

theorem decoded {s p m n} (ok : ReadOne s p m n) :
    decode s (s.body (p.code m)) = some (.body m n) := by
  unfold decode
  rw [decoded_iff.mpr ok.1]
  rfl

def external : EvalResult.Engine Nat H where
  parse := decode .missing
  eval direct m n h := do
    guard direct
    let (c,t) ← Assignment.run (put m (num n)) h
    match c with
    | .normal u => pure (.normal u,t)
    | .throwValue e => pure (.thrown e,t)
    | .typeError => none

structure Retry (p : Pair) (n : Nat) : Prop where
  parsed : ReadBoth .missing p n
  order : Ordered (num n)
  first : p.first = .reference ∧ Performs external true ⟨false,true⟩
    (.primitive (.text (p.code true))) start (.thrown (.object 3)) afterError
  second : p.second = .normal ∧ Performs external true ⟨false,true⟩
    (.primitive (.text (p.code false))) afterError (.normal (num n)) (created (num n))

theorem retry {p n} (ok : ReadBoth .missing p n) : Retry p n := by
  have e := ordered (num n)
  refine ⟨ok,e,⟨ok.1.2,?_⟩,⟨ok.2.2,?_⟩⟩
  · exact .complete (text:=p.code true) (c:=.thrown (.object 3)) rfl rfl (decoded ok.1) rfl
  · exact .complete (text:=p.code false) (c:=.normal (num n)) rfl rfl (decoded ok.2) rfl

def localVar : EvalResult.Engine Nat EvalCells.Store where
  parse := decode .declared
  eval direct m n h := do
    guard direct
    let .ready d := EvalCells.gate true direct m h "var_declared" none | none
    let s ← EvalCells.instantiate d h "var_declared" none
    let t ← EvalCells.writeVar s d "var_declared" (num n)
    pure (.normal (num n),t)

structure Scoped (v : V) (p : Pair) (m : Bool) (n : Nat) : Prop where
  parsed : ReadOne .declared p m n
  updates : LocalAssignment m v (num n)
  normal : p.expected m = .normal ∧ Performs localVar true ⟨false,true⟩
    (.primitive (.text (p.code m))) (localStart v) (.normal (num n))
      (declared m v (some (num n)))

theorem scoped_var {p n m} (v : V) (ok : ReadOne .declared p m n) : Scoped v p m n := by
  refine ⟨ok,local_assignment ..,⟨ok.2,?_⟩⟩
  exact .complete (text:=p.code m) (c:=.normal (num n)) rfl rfl (decoded ok)
    (by cases m <;> rfl)

-- Function(code) prepares an anonymous function without calling it.
structure OnlyParse (v : V) (p : Pair) (m : Bool) (n : Nat) : Prop where
  parsed : ReadOne .compiled p m n
  prepared : DynamicFunction.Prepared identity identity () [p.code m]
     (.ok ⟨[],p.code m⟩,())
  absent : (global v).own (key "undeclared_at_compiletime") = none

theorem untouched {p n m} (v : V) (ok : ReadOne .compiled p m n) : OnlyParse v p m n :=
  ⟨ok,SmStrictSyntax.prepared _,rfl⟩

end JsProof.Test262.SmStrictGlobal
