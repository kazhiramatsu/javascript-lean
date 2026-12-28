import Test262ChainEvalScope

/-!
Both the optional-chain execution and the inner Script are checked for arbitrary caller strictness. Disabling the string compilation hook makes the operation unsupported. The exact caller heap is retained on this read-only program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainEval
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open EvalScopes (State Store Memory evaluator setCell lookupValue load Loaded)

def deliver : Option (EvalResult.Completion × State) → Option (Outcome Memory V)
  | some (.normal v,t) => some (.normal v,t.heap)
  | some (.thrown e,t) => some (.throwValue e,t.heap)
  | _ => none

/-- EvaluateCall for OptionalExpression never takes the direct-eval
branch. Require the actual intrinsic, an absent receiver and one
primitive string. An unsupported program does not become an exception. -/
def ops (s : State) (strict strings : Bool) : Ops Memory V Text where
  read := ChainFlow.data
  index h raw := some (.normal raw,h)
  arguments h text := some (.normal [.primitive (.text text)],h)
  invoke h f receiver args :=
    if f = evaluator ∧ receiver = .undef then
      match args with
      | [.primitive (.text text)] =>
        deliver (EvalResult.perform engine strings ⟨strict,false⟩ (.primitive (.text text))
          {s with heap := h})
      | _ => none
    else none

def call (s : State) (strict strings : Bool) (text : Text) :=
  run (ops s strict strings) s.heap (.value evaluator) [.next true (.apply text)]

theorem dispatched (s : State) (strict strings : Bool) (text : Text) :
    call s strict strings text =
      deliver (EvalResult.perform engine strings ⟨strict,false⟩ (.primitive (.text text)) s) := by
  change chain (chain (deliver (EvalResult.perform engine strings ⟨strict,false⟩
    (.primitive (.text text)) s)) _) _ = _
  cases EvalResult.perform engine strings ⟨strict,false⟩ (.primitive (.text text)) s with
  | none => rfl
  | some step =>
    obtain ⟨c,_⟩ := step
    cases c <;> rfl

theorem unsupported (s : State) (strict : Bool) (text : Text) :
    call s strict false text = none := by rw [dispatched];rfl

def client (c : Caller) (strict : Bool) (outer inner : V) (text : Text) := do
  let s := c.enter strict outer inner
  let (actual,t) ← load s strict "eval"
  guard (actual = evaluator)
  call t strict true text

theorem client_eq (c : Caller) (strict : Bool) (outer inner : V) (text : Text) :
    client c strict outer inner text = call (c.enter strict outer inner) strict true text := by
  unfold client
  dsimp only
  rw [intrinsic]
  rfl

theorem via_global (c : Caller) (strict : Bool) (outer inner : V) {text : Text}
    (ok : CheckedSource text) :
    client c strict outer inner text =
      some (.normal outer,(c.enter strict outer inner).heap) := by
  rw [client_eq,dispatched,EvalResult.perform_iff.mpr (contrast c strict outer inner ok).1]
  rfl

theorem client_iff {c strict outer inner text out} :
    client c strict outer inner text = some out ↔
      CheckedSource text ∧ out = (.normal outer,(c.enter strict outer inner).heap) := by
  constructor
  · intro ok
    have ran := ok
    rw [client_eq,dispatched] at ran
    cases called : EvalResult.perform engine true ⟨strict,false⟩ (.primitive (.text text))
        (c.enter strict outer inner) with
    | none => rw [called] at ran;cases ran
    | some step =>
      obtain ⟨result,t⟩ := step
      unfold EvalResult.perform at called
      obtain ⟨_,_,body⟩ := unpack called
      obtain ⟨_,parsed,_⟩ := unpack body
      have innerSource := (decoded parsed).2
      exact ⟨innerSource,Option.some.inj (ok.symm.trans (via_global c strict outer inner innerSource))⟩
  · rintro ⟨src,rfl⟩
    exact via_global c strict outer inner src

theorem uses_global {c strict outer inner text v t}
    (ok : client c strict outer inner text = some (.normal v,t)) :
    let s := c.enter strict outer inner
    Loaded s strict "eval" evaluator s ∧ CheckedSource text ∧
    Runs (ops s strict true) s.heap (.value evaluator) [.next true (.apply text)]
      (.normal v,t) ∧
    Loaded (s.enter 3 false) false "a" v (s.enter 3 false) ∧ v = outer ∧ t = s.heap := by
  obtain ⟨src,eq⟩ := client_iff.mp ok
  cases eq
  rw [client_eq] at ok
  exact ⟨EvalScopes.load_iff.mp (intrinsic ..),src,run_iff.mp ok,
    EvalScopes.load_iff.mp (global_read ..),rfl,rfl⟩

end JsProof.Test262.ChainEval
