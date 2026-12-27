import Test262AssignmentEnvCounterMessage

/-!
Attach a distinct hypothetical diagnostic to a source whose standard
semantics pass. No claim about internal engine actions is made.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnvCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open AssignmentEnv
open ObjectBox (World State)
open Objects.Compound.Env (Record Resolves)
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take)
open ProxyOrigin.Read (stringKey)

def check (ts : Tokens) (p : AssignmentEnv.Program) (actual : V) (message : String) : Bool :=
  (bytes message).all (fun c => c.toNat ≤ 127) &&
    decide (predict ts p = some (actual,str message))

def Counterfactual (effective : String) (actual : V) (message : String) : Prop :=
  (bytes message).all (fun c => c.toNat ≤ 127) = true ∧
  ∃ ts p h u, LexedWith AssignmentEnv.lexAll false effective ts ∧
    AssignmentEnv.parse ts = some p ∧ Passed p h ∧ FirstFailure ts p actual (str message) u ∧ h ≠ u

theorem alternative {src header body : String} {ts : Tokens} {p : AssignmentEnv.Program}
    {actual : V} {message : String}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : AssignmentEnv.lexAll body = .ok ts) (read : AssignmentEnv.parse ts = some p)
    (evaluated : p.check = true) (checked : check ts p actual message = true) :
    Counterfactual (script false src) actual message := by
  rw [check,Bool.and_eq_true] at checked
  obtain ⟨h,normal⟩ := check_iff.mp evaluated
  obtain ⟨u,bad⟩ := predict_iff.mp (of_decide_eq_true checked.2)
  exact ⟨checked.1,ts,p,h,u,lexedWith AssignmentEnv.lexAll bind comment lex false,read,
    normal,bad,differs normal bad⟩

theorem Counterfactual.standard {effective message : String} {actual : V}
    (counter : Counterfactual effective actual message) : AssignmentEnv.Pass false effective := by
  obtain ⟨_,ts,p,h,_,lex,read,normal,_⟩ := counter
  exact ⟨rfl,ts,p,h,lex,read,normal⟩
end JsProof.Test262.AssignmentEnvCounter
