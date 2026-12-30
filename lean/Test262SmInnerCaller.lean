import Test262SmInnerCallerSettle

/-!
A diagnostic Script certificate. The Script returns the second promise even when both accesses throw. A policy-independent success would therefore be invalid.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmInnerCaller
open Objects
open CallerPolicy (Policy Answer Frame Stack Kind localStrict)
open FunctionAccess (property poison receiver Log Store)
open GeneratorMeta (V)

structure Record where
  a : Exit
  b : Exit
  attempts : List (V × Bool)

def inspect (host : Host) (script : Bool) (p : Program) : Record :=
  let a := query host script p.first
  let b := query host script p.second
  ⟨exitOf 8 a,exitOf 9 b,trace 8 a ++ trace 9 b⟩

def expected : Host → Bool → Record
  | .standard,_ | _,true => ⟨.accessError,.accessError,[]⟩
  | .conceal,false =>
    ⟨.implicit,.implicit,[(.primitive .null,true),(.primitive .null,true)]⟩
  | .reveal,false =>
    ⟨.harnessError,.implicit,[(.object 8,false),(.primitive .null,true)]⟩

def canonical : Program := ⟨false,true⟩

theorem classification (host : Host) (strict : Bool) :
    inspect host strict canonical = expected host strict := by
  cases host <;> cases strict <;> rfl

def Record.tasks (r : Record) : Tasks := final {} r.a r.b
def Record.notices (r : Record) := r.tasks.unhandled.reverse

def notices : Host → Bool → List Nat
  | .standard,_ | _,true => [0,1]
  | .reveal,false => [0]
  | .conceal,false => []

theorem tracker (host : Host) (strict : Bool) :
    (expected host strict).notices = notices host strict := by
  cases host <;> cases strict <;> rfl

def start (s : Tasks) (e : Exit) : Option (Async.Value × Tasks) := do
  let t ← s.alloc.settle s.fresh (e.answer s.fresh)
  pure (.promise s.fresh,t)

def run (s : Tasks) (r : Record) : Option (Async.Value × Tasks) := do
  let (_,next) ← start s r.a
  start next r.b

theorem returns (s : Tasks) (r : Record) :
    run s r = some (.promise (s.fresh+1),final s r.a r.b) := by
  unfold run start
  rw [(settlement s r.a).complete]
  change (do
    let t ← (updated s r.a).alloc.settle (updated s r.a).fresh (r.b.answer (updated s r.a).fresh)
    pure (Async.Value.promise (updated s r.a).fresh,t)) = _
  rw [(settlement _ r.b).complete]
  rfl

structure Behavior (p : Program) (host : Host) (strict : Bool) : Prop where
  first : Access host strict p.first 8 []
  next : Access host strict p.second 9 (host.policy.tick [])
  classified : inspect host strict p = expected host strict
  checked : (inspect host strict p).notices = notices host strict
  completion : run {} (inspect host strict p) = some (.promise 1,(expected host strict).tasks)
  retained : Both {} (expected host strict).tasks (expected host strict).a (expected host strict).b

theorem behavior (host : Host) (strict : Bool) : Behavior canonical host strict := by
  refine ⟨accessed ..,accessed ..,classification ..,?_,?_,both ..⟩
  · rw [classification]; exact tracker ..
  · rw [classification]; exact returns ..

def Runs (p : Program) :=
  p = canonical ∧ ∀ host strict, Behavior p host strict

def approved (p : Program) := !p.first && p.second

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    have h : p = canonical := by
      obtain ⟨a,b⟩ := p
      cases a <;> cases b <;> first | rfl | cases ok
    subst p
    exact ⟨rfl,behavior⟩
  · rintro ⟨rfl,_⟩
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


theorem Pass.outcomes (seen : Pass strict source) (host : Host) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Behavior p host strict := by
  obtain ⟨ts,p,spelling,read,_,all⟩ := seen
  exact ⟨ts,p,spelling,read,all host strict⟩

theorem accepted_only (host : Host) (strict : Bool) :
    (expected host strict).notices = [] ↔ host = .conceal ∧ strict = false := by
  rw [tracker]
  cases host <;> cases strict <;> decide

end JsProof.Test262.SmInnerCaller
