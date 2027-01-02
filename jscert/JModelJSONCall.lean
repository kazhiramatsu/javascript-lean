import JModelJSONParsed
import Test262JSONDirectRun

/-!
Closed JSON.parse invocations. A bound Symbol raises before the parser.
A scalar evaluation followed by ToString preserves the current binding.
The normal and invalid parser cases both start from its actual spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONCall
open Test262 Values JSONDirect
open AsyncMachine (Ends)
open Flow.Linear (Code)
open ImmutableMachine (ask query)

def symbol (name : String) : Code Binding JSONGrammar.Result :=
  ask fun b => if b = some name then some .typeError else none

def cast (literal : JSONDirect.Literal) : Code Binding Text :=
  (ask (fun _ => literal.eval)).bind fun d => ask (fun _ => stringify d)

theorem spelling {v s} : stringify v = some s ↔ AsText v s := by
  refine ⟨as_text,?_⟩
  intro h
  cases h with
  | number printed read => exact NumberText.render_iff.mpr ⟨printed,read⟩
  | _ => rfl

theorem converted {b c lit txt} :
    Ends (cast lit) b txt c ↔ (∃ v, lit.eval = some v ∧ AsText v txt) ∧ b = c := by
  rw [cast,AsyncMachine.bind]
  constructor
  · rintro ⟨v,_,first,last⟩
    obtain ⟨eq,rfl⟩ := query.mp first
    obtain ⟨text,rfl⟩ := query.mp last
    exact ⟨⟨v,eq,spelling.mp text⟩,rfl⟩
  · rintro ⟨⟨v,eq,txt⟩,rfl⟩
    exact ⟨v,_,query.mpr ⟨eq,rfl⟩,query.mpr ⟨spelling.mpr txt,rfl⟩⟩

def Call (b : Binding) : Operand → JSONGrammar.Result → Prop
  | .symbol name,r => Ends (symbol name) b r b
  | .scalar lit,r => ∃ txt, Ends (cast lit) b txt b ∧ JSONParsed.Parsed txt r

theorem call {b a out} : Call b a out ↔ Called b a out := by
  constructor
  · cases a with
    | symbol name =>
      intro h
      have eq := (query.mp h).1
      by_cases bound : b = some name
      · rw [ite_eq_left bound] at eq
        cases eq
        exact .symbol bound
      · rw [ite_eq_right bound] at eq; cases eq
    | scalar lit =>
      rintro ⟨_,ran,data⟩
      obtain ⟨v,ev,s⟩ := (converted.mp ran).1
      exact .scalar ev s (JSONParsed.parsed.mp data)
  · intro h
    cases h with
    | scalar ev s data =>
      exact ⟨_,converted.mpr ⟨⟨_,ev,s⟩,rfl⟩,JSONParsed.parsed.mpr data⟩
    | symbol bound =>
      rw [Call,symbol,query,ite_eq_left bound]
      exact ⟨rfl,rfl⟩

def Record (b : Binding) (a : Operand) (e : Expected) :=
  ∃ out, Call b a out ∧ Observed e out

theorem record {b a e} : Record b a e ↔ Observation b a e :=
  exists_congr fun _ => and_congr call .rfl

end JsProof.JSCert.Registered.JSONCall
