import Test262DynamicEvalObserve
import Test262DynamicIndirectRead

/-!
Read the outer direct call, both synchronous identity checks, a single handler with one or more assertions over live namespace bindings, and its terminal two-arm observer. Reject empty handlers, unconsumed input and unrelated eval strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicEval
open Values
open JsProof.Test262.Runtime (Tokens)
open DynamicArgument (Claim)
open DynamicIndirect (identityChecks endThen)
open Objects.Assign (bind_some_iff)
open ModuleAsync.Read (take name)

def binding (ts : Tokens) : Option (String × Text × Tokens) := do
  let (x,t) ← name (← take [.word "const"] ts)
  let ⟨.str units,_⟩ :: t ← take [.eq,.word "eval",.lp] t | none
  return (x,units,← take [.rp,.semi] t)

def handler (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.word x,.dot,.word "then",.lp] ts
  let (y,t) ← name t
  guard (x != y)
  return (y,← take [.lc] (← DynamicSyntax.Read.arrow t))

def assertion (y : String) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word y,.dot] ts
  let ⟨.word key,_⟩ :: t := t | none
  let (datum,t) ← ModuleLive.Parse.literal (← take [.comma] t)
  return (⟨key,datum⟩,← DynamicReuse.Read.message t)

def rest (y : String) : Nat → Tokens → Option (List Claim)
  | 0,_ => none
  | n+1,ts => match ts with
    | ⟨.rc,_⟩ :: _ => do
      let [] ← endThen ts | none
      pure []
    | _ => do
      let (c,t) ← assertion y ts
      pure (c :: (← rest y n t))

inductive Body (y : String) : Tokens → List Claim → Prop where
  | done {ts} : endThen ts = some [] → Body y ts []
  | next {ts t c cs} : assertion y ts = some (c,t) → Body y t cs → Body y ts (c::cs)

theorem read_rest {y fuel ts cs} (ok : rest y fuel ts = some cs) : Body y ts cs := by
  induction fuel generalizing ts cs with
  | zero => cases ok
  | succ n ih =>
    unfold rest at ok
    split at ok
    · obtain ⟨tail,finished,ok⟩ := bind_some_iff.mp ok
      cases tail with
      | cons => cases ok
      | nil => cases ok; exact .done finished
    · obtain ⟨⟨c,t⟩,test,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,bodyOk,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .next test (ih bodyOk)

structure Program where
  evalText : Text
  claims : List Claim
  deriving Repr

def parse (ts : Tokens) : Option Program := do
  let (x,units,t) ← binding ts
  let t ← identityChecks [.word x] t
  let (y,t) ← handler x t
  let (first,t) ← assertion y t
  return ⟨units,first :: (← rest y (t.length+1) t)⟩

def script (strict : Bool) (source : String) := Runtime.tokenize strict source >>= parse

structure Caller (strict : Bool) (source : String) (p : Program) : Prop where
  read : script strict source = some p
  nonempty : p.claims ≠ []
  clauses : ∃ ts x y u v w, Runtime.Lex.Scanned true true (bytes source) ts ∧
    binding ts = some (x,p.evalText,u) ∧ identityChecks [.word x] u = some v ∧
    handler x v = some (y,w) ∧ Body y w p.claims

theorem both {text p} (ok : script false text = some p) (strict : Bool) : Caller strict text p := by
  obtain ⟨ts,raw,steps⟩ := bind_some_iff.mp ok
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict text).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,source,steps⟩,?_,?_⟩
  all_goals
    unfold parse at steps
    obtain ⟨⟨x,units,u⟩,evalStep,steps⟩ := bind_some_iff.mp steps
    obtain ⟨v,props,steps⟩ := bind_some_iff.mp steps
    obtain ⟨⟨y,w⟩,handlerStep,steps⟩ := bind_some_iff.mp steps
    obtain ⟨⟨first,t⟩,head,steps⟩ := bind_some_iff.mp steps
    obtain ⟨tail,last,steps⟩ := bind_some_iff.mp steps
    cases steps
  · intro empty; cases empty
  · exact ⟨ts,x,y,u,v,w,Runtime.tokenize_sound source,evalStep,props,handlerStep,
      .next head (read_rest last)⟩

end JsProof.Test262.DynamicEval
