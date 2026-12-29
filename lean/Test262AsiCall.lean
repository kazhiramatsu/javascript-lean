import Test262AsiCallRun
import Test262AsiCallRead

/-!
A successful source proof includes the exact completion, a check for
every declared binding in source order, and the number of source-defined
function calls. The Script observer compares only externally visible
values, without rewriting functions to collect hidden call counts.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call
open GeneratorMeta (V num key)
open BinaryScript (World)
open JsProof.Objects (ObjectId)

inductive Expected where
  | primitive (d : Datum)
  | function

structure Report where
  completion : Datum
  bindings : List (String × Expected)
  calls : Nat

def observed (s : Memory) (kv : String × Expected) :=
  match read s [] kv.1,kv.2 with
  | some (.primitive d),.primitive value => decide (d = value)
  | some (.object id),.function => BinaryScript.callable s.heap id && (lookup s id).isSome
  | _,_ => false

def agreement (p : Script) (r : Report) (c : Option V) (s : Memory) :=
  decide (c = some (.primitive r.completion) ∧ p.flatMap names = r.bindings.map Prod.fst ∧
    s.calls.length = r.calls) && r.bindings.all (observed s)

def check (p : Script) :=
  match init p with
  | none => false
  | some s => (run p (none,s)).isSome

def matchesReport (p : Script) (r : Report) :=
  match init p with
  | none => false
  | some s =>
    match run p (none,s) with
    | none => false
    | some (c,t) => agreement p r c t

def Agrees (p : Script) (r : Report) :=
  ∃ s t, init p = some s ∧ Runs p (none,s) (some (.primitive r.completion),t) ∧
    p.flatMap names = r.bindings.map Prod.fst ∧ t.calls.length = r.calls ∧
    ∀ kv ∈ r.bindings, observed t kv = true

theorem agrees (ok : matchesReport p r = true) : Agrees p r := by
  unfold matchesReport at ok
  cases start : init p with
  | none => rw [start] at ok; cases ok
  | some s =>
    rw [start] at ok
    dsimp only at ok
    cases h : run p (none,s) with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨c,t⟩ := pair
      rw [h] at ok
      dsimp only [agreement] at ok
      rw [Bool.and_eq_true,decide_eq_true_eq,checked_all] at ok
      obtain ⟨⟨rfl,globals,numCalls⟩,matchesAll⟩ := ok
      exact ⟨s,t,start,sound h,globals,numCalls,matchesAll⟩

def Reported (r : Report) (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Scan.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Agrees p r

theorem reports {raw header body ts p r}
    (bound : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : matchesReport p r = true) (strict : Bool) : Reported r strict (script strict raw) :=
  ⟨header,body,ts,p,congrArg (script strict) bound,comment,scanned lex,parsed,agrees ok⟩

end Call

end JsProof.Test262.Asi
