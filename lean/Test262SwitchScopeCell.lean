import Test262TrySwitchDispatch
import Test262ScopeEvalInstantiation
import Test262AsyncNamedScopeCell
import Test262GeneratorMetaEval

/-!
A switch lexical binding lives at a per-block address. Capturing it before initialization is allowed. Calls dereference the current store. A block without a lexical x delegates both reads and direct sloppy eval to the caller's global var x. An uninitialized read gives no positive observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open Values (Text Datum)
open AsyncNamedScope (get)
open GeneratorMeta (unpack repack)

inductive Site where
  | global
  | block
  | lexical (index : Nat)

inductive Addr where
  | global
  | localCell (index : Nat)

abbrev Env := AsyncNamedScope.Environment Addr

def root : Env := [some ⟨.global,true,false⟩]

def Site.chain : Site → Env
  | .global => root
  | .block => none::root
  | .lexical n => some ⟨.localCell n,true,false⟩::root

def Site.interval : Site → ScopeEval.Interval
  | .global => []
  | .block => [[]]
  | .lexical _ => [["x"]]

def lookup {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (a,v)::tail => if k = a then some v else lookup k tail

structure Store where
  outer : Datum
  next : Nat := 0
  slots : List (Nat × Datum) := []
  saved : List (String × Env) := []
  evals : List (ScopeEval.Interval × Text × Datum) := []
  reads : List (Option String × Datum) := []

def Store.fetch (s : Store) (env : Env) : Option Datum := do
  match ← get env with
  | .global => some s.outer
  | .localCell i => lookup i s.slots

def Store.openBlock (s : Store) (lexical : Bool) : Site × Store :=
  if lexical then (.lexical s.next,{s with next := s.next+1}) else (.block,s)

def Store.write (s : Store) (v : Datum) := {s with outer := v}

def Store.initialize (s : Store) (i : Nat) (v : Datum) :=
  {s with slots := (i,v)::s.slots}

def Store.capture (s : Store) (name : String) (site : Site) :=
  {s with saved := (name,site.chain)::s.saved}

def Store.call (s : Store) (name : String) : Option Datum := do
  let env ← lookup name s.saved
  s.fetch (none::env)

theorem address (s : Store) (name : String) (site : Site) :
    (s.capture name site).call name = s.fetch site.chain := by
  have first : lookup name (s.capture name site).saved = some site.chain := by
    unfold Store.capture;dsimp only
    rw [lookup,ite_eq_left rfl]
  rw [Store.call,first]
  rfl

theorem tdz (s : Store) (k : String) (clear : lookup s.next s.slots = none) :
    let p := s.openBlock true
    (p.2.capture k p.1).call k = none := by
  dsimp only
  rw [address]
  exact clear

theorem later (s : Store) (i : Nat) (k : String) (v w : Datum) :
    (((s.capture k (.lexical i)).initialize i v).write w).call k = some v := by
  change (((s.initialize i v).write w).capture k (.lexical i)).call k = some v
  rw [address]
  change lookup i ((i,v)::s.slots) = some v
  rw [lookup,ite_eq_left rfl]

theorem outer_same (s : Store) (k : String) (v : Datum) :
    ((s.capture k .block).write v).call k = some v ∧
    ((s.capture k .global).write v).call k = some v := by
  change ((s.write v).capture k .block).call k = some v ∧
    ((s.write v).capture k .global).call k = some v
  rw [address,address]
  exact ⟨rfl,rfl⟩

theorem distinct (s : Store) {i j : Nat} (ne : i ≠ j) (k : String) (v w : Datum) :
    (((s.capture k (.lexical i)).initialize i v).initialize j w).call k = some v := by
  change (((s.initialize i v).initialize j w).capture k (.lexical i)).call k = some v
  rw [address]
  change lookup i ((j,w)::(i,v)::s.slots) = some v
  rw [lookup,ite_eq_right ne,lookup,ite_eq_left rfl]

def direct (site : Site) (text : Text) (s : Store) : Option Store := do
  let ⟨⟨name,some value⟩,.caller⟩ ← ScopeEval.perform false site.interval text | none
  guard (name = "x")
  pure {s with outer := value,evals := (site.interval,text,value)::s.evals}

theorem performed {site text s t} (hit : direct site text s = some t) :
    ∃ v, ScopeEval.Performed false site.interval text ⟨⟨"x",some v⟩,.caller⟩ ∧
      t = {s with outer := v,evals := (site.interval,text,v)::s.evals} := by
  obtain ⟨⟨⟨name,opt⟩,place⟩,code,rest⟩ := unpack hit
  cases opt with
  | none => cases place <;> cases rest
  | some v =>
    cases place with
    | caller =>
      obtain ⟨_,same,last⟩ := unpack rest
      have eq : name = "x" := ScopeEval.allowed same
      subst name
      cases last
      exact ⟨v,ScopeEval.performed code,rfl⟩
    | _ => cases rest

end JsProof.Test262.SwitchScope
