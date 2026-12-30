import Test262SmSuperAbsentCalls
import Test262SmSuperAbsentGetter

/-!
An unchecked array key has no execution certificate. Successful scans establish the assertion counts or the independent user catch, with the correct detached receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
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


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

def approved (_strict : Bool) : Program → Bool
  | .getter _ _ idx => decide (idx = ascii "try")
  | _ => true

def Runs (strict : Bool) : Program → Prop
  | .chain k last => Chain strict k last
  | .calls name a b c => MissingCalls name a b c
  | .getter name k idx => idx = ascii "try" ∧ Getter.Trace name k

theorem approved_iff {strict p} : approved strict p = true ↔ Runs strict p := by
  cases p with
  | chain k last => exact ⟨fun _ => chain_ok _ _ _,fun _ => rfl⟩
  | calls name a b c => exact ⟨fun _ => calls_ok _ _ _ _,fun _ => rfl⟩
  | getter name k s =>
    exact ⟨fun h => ⟨of_decide_eq_true h,Getter.traces _ _⟩,fun h => decide_eq_true h.1⟩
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

end JsProof.Test262.SmSuperAbsent
