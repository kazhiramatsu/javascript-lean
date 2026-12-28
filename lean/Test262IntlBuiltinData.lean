import Test262IntlAPI
import Test262Methods
import Test262TemporalBuiltin
import Test262ConstructorCalls

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.IntlBuiltin
open Objects
open GeneratorMeta (V key ascii flag str)
open TemporalBuiltin (Parents Target Live)
open Constructors (Binds)

/- A namespace selects the registry, not the answer to any assertion.
   Ordinary method paths use either the global object or Intl as root.
   A constructor always uses the Intl root. -/
structure Method where
  intl : Bool
  owner : String
  prototype : Bool
  name : String
  deriving Lean.ToExpr

def Method.path (m : Method) : Constructors.Path :=
  let tail := if m.prototype then ["prototype",m.name] else [m.name]
  if m.intl then ⟨"Intl",m.owner :: tail⟩ else ⟨m.owner,tail⟩

def Method.table (m : Method) :=
  if m.intl then IntlAPI.methods m.owner
  else if m.owner = "Intl" then IntlAPI.methods "" else Properties.standard m.owner

def Method.attempt (m : Method) : Constructors.Attempt :=
  ⟨none,.arrow,m.path,[],none⟩

/-- Both the harness probe and the direct empty-argument construction
    use the same unique intrinsic. The failure precedes prototype lookup. -/
def Method.Rejected (m : Method) :=
  ∃ entry, Binds m.table m.path.names entry ∧
    (∀ e, Binds m.table m.path.names e → e = entry) ∧
    Constructors.HelperReturns (.method entry) false ∧
    (∀ b, Constructors.HelperReturns (.method entry) b → b = false) ∧
    (∀ probe : Constructors.Probe, probe.asserted false) ∧
    ∀ now start, Constructors.EvaluateNew m.table now m.attempt start .typeError start

def Method.known (m : Method) :=
  (Constructors.lookup m.table m.path.names).isSome

theorem rejected {m : Method} (ok : m.known = true) : m.Rejected := by
  cases eq : Constructors.lookup m.table m.path.names with
  | none => rw [Method.known,eq] at ok; cases ok
  | some entry =>
    have bound := Constructors.lookup_iff.mp eq
    refine ⟨entry,bound,fun _ other => other.unique bound,Constructors.helper_false _,
      fun _ run => Constructors.helper_exact run,Constructors.Probe.asserts_false,?_⟩
    intro now start
    exact .rejects .direct bound .done (Constructors.method_not_constructor _)

inductive Site where
  | constructor (owner : String)
  | member (method : Method)
  deriving Lean.ToExpr

def Site.target : Site → Target
  | .constructor name => .ctor name
  | .member m => .method m.owner m.prototype m.name

def Site.helper : Site → Bool
  | .constructor _ => false
  | .member _ => true

def Site.known : Site → Bool
  | .constructor x => TemporalBuiltin.attached IntlAPI.constructors ["Intl"] x
  | .member m => m.known

def Site.Listed : Site → Prop
  | .constructor x => ∃ m, m ∈ IntlAPI.constructors ∧ m.owner = ["Intl"] ∧ m.key = x
  | .member m => m.Rejected

theorem listed {s : Site} (ok : s.known = true) : s.Listed := by
  cases s with
  | constructor => exact TemporalBuiltin.selected ok
  | member => exact rejected ok

inductive Form where
  | literal | localName (binding : String) | typeCheck | throws
  deriving Lean.ToExpr

structure Program where
  site : Site
  form : Form
  deriving Lean.ToExpr

def Form.suited : Form → Site → Bool
  | .literal,_ => true
  | .localName x,.member m => decide (x = m.name) &&
      (x == "formatRange" || x == "formatRangeToParts")
  | .typeCheck,.member _ | .throws,.member _ => true
  | _,_ => false

def check (helper : Bool) (p : Program) :=
  decide (p.site.helper = helper) && p.site.known && p.form.suited p.site

end JsProof.Test262.IntlBuiltin
