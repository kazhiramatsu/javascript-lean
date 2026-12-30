import Test262SmClassDirectStatic
import Test262StaticArrowRun

/-!
Four ordinary class programs under both Script modes. The observer checks the final completion including UpdateEmpty in the declaration-only case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassDirect
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)

open SmSuperDispatch (number)

open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmSuperDispatch (Invoked)
open ClassDefinition (Parent)


-- Static-only class declaration lists finish with empty completions.
-- The other branches end in a successful assertion returning undefined.
def finalValue : Program → Option V
  | .statics _ => none
  | _ => some .undef

def result (strict : Bool) (p : Program) :=
  StaticArrow.finishScript
    (StaticArrow.appendValue (StaticArrow.directive strict) (.normal (finalValue p)))

theorem declarations (rs : List Pair) (strict : Bool) :
    result strict (.statics rs) = .normal (if strict then str "use strict" else .undef) := by
  cases strict <;> rfl

def approved : Program → Bool
  | .denied .. => true
  | .name _ b t => Properties.same (str b) (.primitive (.text t))
  | .strings _ _ left right => Properties.same (flag false) (flag left) &&
      Properties.same (flag false) (flag right)
  | .statics rs => !rs.isEmpty

def Runs : Program → Prop
  | .denied a b c d => Six a b c d
  | .name a b t => Forwarded a b ∧ Properties.same (str b) (.primitive (.text t)) = true
  | .strings a b x y => selects false (.quoted (ascii "constructor")) = true ∧
      Returned a b ∧ Properties.same (flag false) (flag x) = true ∧
      Properties.same (flag false) (flag y) = true
  | .statics rs => (!rs.isEmpty) = true ∧ ∃ t, Sequential rs FunctionNew.start t

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  cases p with
  | denied => exact ⟨fun _ => denied ..,fun _ => rfl⟩
  | name => exact ⟨fun ok => ⟨derived_name ..,ok⟩,fun ok => ok.2⟩
  | strings =>
    exact ⟨fun ok => ⟨classification.2.1,returned_object ..,Bool.and_eq_true_iff.mp ok⟩,
      fun ok => Bool.and_eq_true_iff.mpr ok.2.2⟩
  | statics rs =>
    obtain ⟨t,run,_⟩ := sequence rs FunctionNew.start
    exact ⟨fun nonempty => ⟨nonempty,t,run⟩,fun ok => ok.1⟩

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

end JsProof.Test262.SmClassDirect
