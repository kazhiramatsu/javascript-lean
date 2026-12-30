import Test262AsyncTargetUnaryRun
import Test262AsyncTargetUnaryJobs

/-!
Eight synchronous unary probes followed by one asyncTest callback. Read the operators and expected literals from the source. No completion claim can omit the awaited comparison or its following helper reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncTargetUnary
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open JsProof.Values (Text Number Datum)
open DynamicUnary (Operator)

structure Program where
  probes : List Probe
  awaited : Datum
  deriving Repr, Lean.ToExpr

def approved (p : Program) :=
  decide (p.probes.length = 8) && checked p.probes && Harness.same .undef p.awaited

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ p.probes.length = 8 ∧
  (∀ s, Spelling s → ObservedNumber s) ∧
  (∀ a ∈ p.probes, Probe.Ran strict a) ∧ Ended strict p.awaited success []

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  obtain ⟨xs,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨length,items⟩ := Bool.and_eq_true_iff.mp xs
  refine ⟨ok,of_decide_eq_true length,fun _ h => converted h,ran strict items,?_⟩
  rw [((Harness.same_iff _ _).mp last).symm]
  exact ended strict

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match DynamicUnary.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "target" "invalid unary input"

theorem scanned {body ts} (ok : lex body = .ok ts) :
    DynamicUnary.Scanned false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases scan : DynamicUnary.scan ((bytes body).length+1) false (bytes body) with
  | none => rw [scan] at ok;cases ok
  | some xs => rw [scan] at ok;cases ok;exact DynamicUnary.scanned scan

def target := take [.word "new",.dot,.word "target"]

def inner (ts : Tokens) : Option Tokens :=
  target ts <|> (do take [.rp] (← target (← take [.lp] ts)))

def term : Nat → Tokens → Option (List Lexeme × Tokens)
  | 0,_ | _,[] => none
  | n+1,t::ts => do
    if let some _ := DynamicUnary.operator t.lexeme then
      let (xs,rest) ← term n ts
      return (t.lexeme::xs,rest)
    return ([],← inner (t::ts))

def expected : Tokens → Option (Datum × Tokens)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.str value,_⟩::ts => some (.text value,ts)
  | ⟨.minus,_⟩::⟨.number 1,_⟩::ts => some (.number (.ofInt (-1)),ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | _ => none

def headAssert := take [.word "function",.lp,.rp,.lc,.word "assert",.dot,.word "sameValue",.lp]
def tailAssert (ts : Tokens) : Option (Datum × Tokens) := do
  let (want,t) ← expected (← take [.comma] ts)
  return (want,← take [.rp,.semi,.rc] t)

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (viaNew,t) ← ((take [.lp] ts).map (false,·)) <|> ((take [.word "new"] ts).map (true,·))
  let (ops,t) ← term 20 (← headAssert t)
  guard (!ops.isEmpty)
  let (want,t) ← tailAssert t
  let t ← if viaNew then take [.semi] t else take [.rp,.lp,.rp,.semi] t
  return (⟨viaNew,ops,want⟩,t)

def sequence : Nat → Tokens → Option (List Probe × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    let (x,t) ← probe t
    let (xs,t) ← sequence n t
    return (x::xs,t)

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← sequence 8 ts
  let t ← AsyncFromSync.tight (← take [.word "asyncTest",.lp,.word "async"] t)
  let t ← target (← take [.word "await"] (← headAssert t))
  let (e,t) ← tailAssert t
  let [] ← take [.rp,.semi] t | none
  return ⟨xs,e⟩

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
    DynamicUnary.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.AsyncTargetUnary
