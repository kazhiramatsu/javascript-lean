import Test262SmClassConstructImplicit
import Test262SmClassConstructExplicit

/-!
Constructor choice and implicit base initialization are invariant under the enclosing Script's strictness directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


def run : Program → Option Store
  | .explicit qs => sequence initial qs
  | .implicit d c => implicitRun d c

def Executes : Program → Store → Prop
  | .explicit qs => Sequence initial qs
  | .implicit d c => ImplicitRun d c

theorem run_iff {p t} : run p = some t ↔ Executes p t := by
  cases p with
  | explicit => exact sequence_iff
  | implicit => exact implicitRun_iff

theorem Executes.unique {p s t} (a : Executes p s) (b : Executes p t) : s = t :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def approved (p : Program) := (run p).isSome
def Runs (p : Program) := ∃ z, Executes p z

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases ran : run p with
    | none => intro ok;cases ok
    | some z => exact fun _ => ⟨z,run_iff.mp ran⟩
  · rintro ⟨z,done⟩
    unfold approved
    rw [run_iff.mpr done]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassConstruct
