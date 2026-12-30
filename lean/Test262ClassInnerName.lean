import Test262ClassInnerNameRead
import Test262ClassInnerNameCases
import Test262ClassInnerNameTrace

/-!
The accepted programs fix all operations but not assertion messages. Verify captured identity, own and inherited access, global resets and the two distinct TypeError origins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

def assertion (h : Store) (name : String) :=
  match Objects.get deny h global (key name) (.object global) 1 with
  | some (.normal v,_) => decide (v = reference)
  | _ => false

def reports (f : Form) :=
  match f with
  | .declaration => assertion d1 "C2" && assertion d2 "C2" &&
      assertion d3 "C2" && assertion d4 "C2"
  | .expression =>
    assertion e1 "Cc" && assertion e2 "Cm" && assertion e3 "Cgx" && assertion e4 "Csx" &&
    assertion e1 "Cv" && assertion e2 "Cv" && assertion e3 "Cv" && assertion e4 "Cv"

def throws (f : Form) (s : Site) : Bool :=
  match Assignment.cause f s with
  | .invalidConstructor =>
    match Assignment.member deny Assignment.uninvoked with
    | some (.normal (.primitive .undef),_) => true
    | _ => false
  | .body =>
    match (writer Assignment.value).invoke (env f) with
    | some (.typeError,_) => true
    | _ => false

def approved : Program → Bool
  | .positive f => reports f
  | .denial => sites.all fun site => throws .declaration site && throws .expression site

def Effects (strict : Bool) : Program → Prop
  | .positive f =>
    Declared strict f ∧ Created f ∧ (∀ v, privateName f v) ∧
    match f with
    | .declaration => Declaration strict
    | .expression =>
      GlobalVar.Placed global deny strict (body cv) (key "Cv") reference (start .expression) ∧
      Expression
  | .denial =>
    (∀ f s, Assignment.Legal f s) ∧
    Assignment.observed = [.body,.body,.body,.invalidConstructor,.body,.body,.body,.body]

def Observed (strict : Bool) (p : Program) := approved p = true ∧ Effects strict p

theorem evaluated {p} (strict : Bool) (ok : approved p = true) :
    Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | positive f =>
    refine ⟨declared strict f,created f,immutable f,?_⟩
    cases f with
    | declaration => exact declaration strict
    | expression => exact ⟨(initialized strict).1,named⟩
  | denial => exact ⟨Assignment.all,Assignment.grouped⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Runtime.Lex.Scanned false false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,AsyncFromSync.scanned scan,parsed,run.1⟩

end JsProof.Test262.ClassInnerName
