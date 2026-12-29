import Test262HTMLDDANullishBasic

/-! Optional accesses and calls. All arrow bodies are closed constants.
Their argument, when present, is a string obtained by a nested chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDANullish
open Objects
open GeneratorMeta (V key)
open HTMLDDAGetMethod (slot)

inductive Base where
  | empty
  | object (field : Option V)
  | arrow (body : V)
  deriving Repr, Lean.ToExpr

inductive Access where
  | named | call
  | computed (k : Values.Text)
  | argument (arg : Values.Text)
  deriving Repr, Lean.ToExpr

structure Chain where
  base : Base
  access : Access
  otherwiseValue : V
  expected : V
  deriving Repr, Lean.ToExpr

def optional (v : V) (run : V → Option V) :=
  if HTMLDDA.demand slot v .coalesce then some (.undef : V) else run v

theorem no_access (run : V → Option V) :
    optional (.primitive .null) run = some (.undef : V) ∧ optional .undef run = some (.undef : V) := ⟨rfl,rfl⟩

def nestedKey (fallbackKey : Values.Text) : Option V := do
  let a ← optional (.primitive .null) (fun _ => none)
  return fallback a (.primitive (.text fallbackKey))

def arguments : Access → Option (List V)
  | .call => some []
  | .argument arg => do return [← nestedKey arg]
  | _ => none

def property : Access → Option Key
  | .named => some (key "x")
  | .computed k => do
    let .primitive (.text name) ← nestedKey k | none
    guard (name = GeneratorMeta.ascii "x")
    return key "x"
  | _ => none

def arrowResult (body : V) (_args : List V) := body

def chain (access : Access) : Base → Option V
  | .empty => optional (.primitive .null) (fun _ => none)
  | .object x =>
    let (i,h) := home.allocate (plain x)
    optional (.object i) fun _ => do load h i (← property access)
  | .arrow body =>
    let (i,_) := home.allocate {prototype := some functionProto}
    optional (.object i) fun _ => do return arrowResult body (← arguments access)

theorem skip_chain (access : Access) : chain access .empty = some (.undef : V) := rfl

theorem retains_field (v : V) :
    chain .named (.object (some v)) = some v ∧
    chain (.computed (GeneratorMeta.ascii "x")) (.object (some v)) = some v := ⟨rfl,rfl⟩

theorem arrow_args (k : Values.Text) (body : V) :
    arguments (.argument k) = some [.primitive (.text k)] ∧
    chain (.argument k) (.arrow body) = some body := ⟨rfl,rfl⟩

def checksChain (c : Chain) : Bool :=
  (chain c.access c.base).any (fun actual =>
    HTMLDDA.strict (fallback actual c.otherwiseValue) c.expected)

def ChainResult (c : Chain) := ∃ actual, chain c.access c.base = some actual ∧
  HTMLDDA.strict (fallback actual c.otherwiseValue) c.expected = true

theorem chain_result {c} (ok : checksChain c = true) : ChainResult c := by
  unfold checksChain at ok
  cases hit : chain c.access c.base with
  | none => rw [hit] at ok; cases ok
  | some v => rw [hit] at ok; exact ⟨v,hit,ok⟩

end JsProof.Test262.HTMLDDANullish
