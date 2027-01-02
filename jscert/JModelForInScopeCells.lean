import JModelForInNames
import Test262ForInScope

/-!
Start each probe with the state produced when evaluating the head.
Bind the emitted name before creating a body closure. The two-iteration
case allocates its lexical cells in the actual key order and calls both
closures, retaining the disjunction's short-circuit invocation counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInScopeCells
open Test262 Test262.ForInScope
open ForOf.Lexical (State Atom Probe enter initializePattern statement globals collect num)
open Values (Text)
open GeneratorMeta (ascii key)
open IsolatedRead
open AsyncMachine (Ends)

def step (k : Text) : Form → Flow.Linear.Code ForOf.Lexical.State Unit
  | .bare _ => .read fun s => .write (ForOf.Lexical.enter s true (text k)).2 (.done ())
  | .localX .. => .read fun s =>
      let (env,t) := initializePattern s ⟨true,1⟩ (characters k)
      .write t (.read fun cell => .write (statement env cell .capture) (.done ()))
  | .sharedX _ after direct => .read fun s =>
      let (env,t) := initializePattern s ⟨false,0⟩ (characters k)
      .write t (.read fun cell =>
        .write (statement env cell (if direct then .capture else .reassign after)) (.done ()))

theorem step_effect (k : Text) (s : ForOf.Lexical.State) (f : Form) :
    Flow.Linear.effect (step k f) s = some ((),visit s k f) := by
  cases f <;> rfl

def probe (f : Form) : Job ForOf.Lexical.State :=
  let (k,v,s) := source f
  (ForInNames.one k v).bind fun field =>
    (sub s (step field f)).bind fun pair => .done pair.2

theorem probe_eq (f : Form) : extract (probe f) = ForInScope.run f := by
  rw [probe,ran]
  dsimp only
  rw [link,ForInNames.one_eq]
  dsimp only [Bind.bind, Option.bind]
  rw [link,box,step_effect]
  rfl

def receiver : GeneratorMeta.Store :=
  ⟨[{prototype := some 1,properties := [(key "a",.fresh (num 0)),
    (key "b",.fresh (num 0))]},{}],()⟩

def pair (outside : Atom) : Job Checks :=
  (ForInNames.keys receiver 5).bind fun names =>
    let groups := collect globals false {outside := .initialized outside} (names.map text)
    demand (testPair groups.1 groups.2)

theorem pair_eq (x : Atom) : extract (pair x) = pairs x := by
  rw [pair,link,ForInNames.enumerated,pairs]
  refine ModuleLogic.transition rfl ?_
  intro keys
  exact asked _

def TDZ (outside : Atom) : Job (List ForOf.Lexical.Answer) :=
  let h : ForOf.Lexical.Memory := {outside := .initialized outside}
  (demand (ForOf.Lexical.load h (ForOf.Lexical.temporary globals true))).bind fun a =>
    .done [a]

theorem tdz_eq (imm : Bool) (x : Atom) : extract (TDZ x) = tdz imm x := rfl

end JsProof.JSCert.Registered.ForInScopeCells
