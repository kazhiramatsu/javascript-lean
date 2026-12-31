import Test262SmTypedBridgeCall
import Test262SmTypedDetachRead

/-!
Bind the foreign constructor and local sort expression to the same source as the local comparison array. Admit up to ten exactly representable, nonnegative Int32 elements per array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBridge
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open SmTypedInput (prepare Prepared layout width)
open TypedSort (Filled Reordered Completes Opens snap)
open TypedArrays.Order (order InOrder Query Allowed)
open TypedColumn (Built witness)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedWith (Image fetches)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Program where
  input : Column
  control : Column
  deriving Lean.ToExpr

def literals (ts : Tokens) : Option (Column × Tokens) := do
  let (ns,t) ← SmTypedDetach.items 10 (← take [.word "Int32Array",.lp,.lb] ts)
  pure (ns.map (fun n => Values.Datum.number (.ofNat n)),← take [.rp] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "g2",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "assert",.dot,.word "compareArray",.lp,.word "Int32Array",
    .dot,.word "prototype",.dot,.word "sort",.dot,.word "call",.lp,.word "new",.word "g2",.dot] ts
  let (xs,t) ← literals t
  let (ys,t) ← literals (← take [.rp,.comma,.word "new"] t)
  let [] ← take [.rp,.semi] t | none
  pure ⟨xs,ys⟩

def approved (p : Program) :=
  exactColumn p.input && exactColumn p.control &&
    decide (order k p.input = some p.control)

structure Runs (p : Program) : Prop where
  source : Exact p.input
  expected : Exact p.control
  forwarded : Entered p.input
  matched : ∀ le, ∃ s t u, Matched p.input p.control le s t u

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,exact_iff,exact_iff]
  constructor
  · rintro ⟨⟨a,b⟩,order⟩
    exact ⟨a,b,entered a,matched a b (TypedArrays.Order.order_iff.mp order)⟩
  · intro run
    obtain ⟨s,t,u,m⟩ := run.matched true
    exact ⟨⟨run.source,run.expected⟩,canonical_result m⟩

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

end JsProof.Test262.SmTypedBridge
