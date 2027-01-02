import FlowLexicalInitLookup
import FlowEvalInterval
import Test262SwitchScopeCell

/-!
A closure resolves the saved environment against the current slot
table, even if saved while a binding was uninitialized. Direct eval
first parses the inner source and walks the declarative interval.
Only a caller-scope declaration initializes the surrounding global.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Datum Text)
open SwitchScope (Store Site Env Addr)
variable {s t : Store} {site : Site} {src : Text} {name : String}

open LexicalInitComposition (resolve resolve_eq)

def load (env : Env) : Code Store Datum :=
  (resolve env).bind fun addr => fetch addr fun
    | .global => .read fun s => .done s.outer
    | .localCell i => .read fun s => fetch (SwitchScope.lookup i s.slots) .done

theorem load_eq (env : Env) (s : Store) :
    effect (load env) s = (s.fetch env).map fun v => (v,s) := by
  rw [load,sequence,resolve_eq,Store.fetch]
  cases AsyncNamedScope.get env with
  | none => rfl
  | some addr =>
    cases addr with
    | global => rfl
    | localCell i =>
      dsimp only [Option.bind,Bind.bind,fetch,effect]
      cases SwitchScope.lookup i s.slots <;> rfl

def call (name : String) : Code Store Datum := .read fun s =>
  fetch (SwitchScope.lookup name s.saved) fun env => load (none::env)

theorem call_eq (name : String) (s : Store) :
    effect (call name) s = (s.call name).map fun v => (v,s) := by
  rw [call,effect,Flow.Linear.lookup,Store.call]
  cases SwitchScope.lookup name s.saved with
  | none => rfl
  | some => exact load_eq _ _

theorem tdz (clear : SwitchScope.lookup s.next s.slots = none) :
    let block := s.openBlock true
    effect (call name) (block.2.capture name block.1) = none := by
  have missing := SwitchScope.tdz s name clear
  dsimp only at missing ⊢
  rw [call_eq,missing]; rfl

theorem later (i : Nat) (v w : Datum) :
    let post := ((s.capture name (.lexical i)).initialize i v).write w
    Trace (call name) post v post := by
  rw [Trace,trace_iff,call_eq,SwitchScope.later]; rfl

def writeEval (site : Site) (code : Text) (plan : ScopeEval.Plan) : Code Store Unit :=
  match plan with
  | ⟨⟨x,some value⟩,.caller⟩ => require (x = "x") <|
    .read fun s => .write {s with outer := value,evals := (site.interval,code,value)::s.evals}
      (.done ())
  | _ => .blocked "no surrounding declaration"

def direct (site : Site) (code : Text) : Code Store Unit :=
  fetch (ScopeEval.Inner.parse code) fun decl =>
    (EvalInterval.route false site.interval decl.name).bind fun place =>
      writeEval site code ⟨decl,place⟩

theorem direct_eq (site : Site) (code : Text) (s : Store) :
    store (direct site code) s = SwitchScope.direct site code s := by
  rw [direct,store_fetch,SwitchScope.direct,ScopeEval.perform]
  cases ScopeEval.Inner.parse code with
  | none => rfl
  | some d =>
    obtain ⟨x,value⟩ := d
    dsimp only [Option.bind,Bind.bind,Option.pure_def]
    rw [store_bind,EvalInterval.route_eq]
    dsimp only [Option.bind,Bind.bind]
    cases ScopeEval.instantiate false site.interval x <;> cases value <;> first | rfl | skip
    rw [writeEval,store_require]; rfl

theorem performed (run : Trace (direct site src) s () t) :
    ∃ v, ScopeEval.Performed false site.interval src ⟨⟨"x",some v⟩,.caller⟩ ∧
      t = {s with outer := v,evals := (site.interval,src,v)::s.evals} := by
  rw [Trace,store_trace,direct_eq] at run
  exact SwitchScope.performed run

end JsProof.Test262.SwitchScopeComposition
