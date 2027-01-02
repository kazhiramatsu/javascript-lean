import FlowClassStringPatternDispatch

/-! The undefined pattern yields empty text. A supplied pattern uses
    ordinary ToString and must parse completely before allocation.
    The resulting pattern has the grammar's exact capture count. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

def convert (v : V) : Code Text :=
  require (Flow.PatternActions.text StringScripts.StringFlow.methods operations v)

theorem convert_iff {v h s t} : Runs machine (convert v) h s t ↔ Converted h v s t := by
  rw [convert,require_iff]
  exact Flow.PatternActions.coerced (ops := operations) StringScripts.StringFlow.models

def sourceOf (d : Datum) : Code Text :=
  if d = .undef then .done [] else convert (.primitive d)

theorem source_iff {h d s t} :
    Runs machine (sourceOf d) h s t ↔ Source h d s t := by
  rw [sourceOf]
  by_cases absent : d = .undef
  · rw [ite_eq_left absent]
    constructor
    · intro ok; cases ok; exact .inl ⟨absent,rfl,rfl⟩
    rintro (⟨_,rfl,rfl⟩ | ⟨no,_⟩)
    · exact .done
    exact False.elim (no absent)
  rw [ite_eq_right absent,convert_iff]
  refine ⟨fun hit => .inr ⟨absent,hit⟩,?_⟩
  rintro (⟨bad,_⟩|⟨_,read⟩)
  · exact False.elim (absent bad)
  exact read

def parseText (s : Text) : Code RegExpSyntax.Literal :=
  insist (charRange s && s.length ≤ 128) <|
    fetch (RegExpSyntax.expression false s.length .empty 0 (s.map Char.ofNat)) fun
    | (p,n,[]) => insist (decide (n = p.slots.length)) (.done ⟨⟨p,n,false,false,false⟩,[]⟩)
    | _ => .blocked "unparsed pattern suffix"

theorem parse_effect (s h) : effect (parseText s) h = (compile s).map (fun p => (p,h)) := by
  rw [parseText,compile]
  cases charRange s && decide (s.length ≤ 128)
  · rfl
  cases RegExpSyntax.expression false s.length .empty 0 (s.map Char.ofNat) with
  | none => rfl
  | some v =>
    rcases v with ⟨p,n,_|_⟩
    · dsimp only [insist,fetch,ite_true,show (guard (true = true) : Option Unit) = some () from rfl,
        Option.bind_eq_bind,Option.bind_some]
      cases decide (n = p.slots.length) <;> rfl
    rfl

theorem parsed_iff {s pat} : compile s = some pat ↔ Compiled s pat := by
  refine ⟨compiled,?_⟩
  rcases pat with ⟨⟨p,n,g,y,i⟩,fs⟩
  rintro ⟨range,grammar,size,⟨rfl,rfl,rfl,rfl⟩⟩
  rw [compile,grammar,range]
  dsimp only [show (guard (true = true) : Option Unit) = some () from rfl,
    Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_true size]
  rfl

theorem parse_iff {s h pat t} : Runs machine (parseText s) h pat t ↔ Compiled s pat ∧ t = h := by
  rw [Flow.Linear.runs_iff,parse_effect,← parsed_iff]
  cases compile s with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some p =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    rintro ⟨eq,rfl⟩; cases eq; rfl

end JsProof.Test262.StringPattern.PatternFlow
