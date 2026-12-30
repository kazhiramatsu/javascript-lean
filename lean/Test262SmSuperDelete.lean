import Test262SmSuperDeleteTrap

/-!
Cover the complete sequence of class methods, prototype changes, exception checks, counter observations and constructor returns in both script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDelete
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)
open SmSuperDispatch (Invoked Changed)

def approved (_strict : Bool) : Program → Bool
  | .element _ _ _ q => decide (q.first = 0 ∧ q.unbound = 0 ∧ q.initialized = 0 ∧ q.detached = 0)
  | .properties _ _ _ n m _ => decide (n = m)

def Runs (strict : Bool) : Program → Prop
  | .element x y z q => Elem.Trace x y z ∧ q.first = 0 ∧ q.unbound = 0 ∧ q.initialized = 0 ∧ q.detached = 0
  | .properties x y z n m text => Named.Method x y n ∧ Named.Preserved strict x y n ∧
      Named.Protected strict x y n text ∧ Named.Final x y z n ∧ n = m

theorem approved_iff {strict p} : approved strict p = true ↔ Runs strict p := by
  cases p with
  | element x y z q =>
    exact ⟨fun h => ⟨Elem.executes x y z,of_decide_eq_true h⟩,fun h => decide_eq_true h.2⟩
  | properties x y z n m msg =>
    exact ⟨fun h => ⟨Named.methods x y n,Named.saved strict x y n,Named.protection strict x y n msg,
      Named.finalRun x y z n,of_decide_eq_true h⟩,fun h => decide_eq_true h.2.2.2.2⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperDelete
