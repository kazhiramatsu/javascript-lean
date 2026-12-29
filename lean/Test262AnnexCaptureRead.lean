import Test262AnnexCaptureEffects

/-!
The effect prefix is recognized only after the exact function f() opening. The retained branch tokens go through the common selected declaration reader. The prefix's assignment, the declaration's return literal and all three probe expressions are separate inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCapture
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)
open AnnexParameter (Slot store Stored stored_iff assertValue asserted_iff)
open AnnexScript (Saved)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken)
open AnnexEval (Reader)
abbrev lex := AsyncFromSync.lexAll

def writes : Reader Nat := fun ts => do
  let t ← take [.word "initialBV",.eq,.word "f",.semi] ts
  let (n,t) ← numberToken (← take [.word "f",.eq] t)
  pure (n,← take [.semi,.word "currentBV",.eq,.word "f",.semi] t)

/-- The standard singleton branch decoder recognizes exactly one
function named f. Extract the effect prefix at that body's opening. -/
def extract : Nat → Reader (Nat × Tokens)
  | 0,_ => none
  | fuel+1,ts =>
    match ts with
    | ⟨.word "function",a⟩::⟨.word "f",b⟩::⟨.lp,c⟩::⟨.rp,d⟩::⟨.lc,e⟩::t => do
      let (n,u) ← writes t
      pure ((n,[⟨.word "function",a⟩,⟨.word "f",b⟩,⟨.lp,c⟩,⟨.rp,d⟩,⟨.lc,e⟩]),u)
    | [] => none
    | hd::tail => do
      let ((n,prior),t) ← extract fuel tail
      pure ((n,hd::prior),t)

inductive Extracted : Tokens → Nat → Tokens → Tokens → Prop
  | atBody : writes t = some (n,u) →
      Extracted (⟨.word "function",a⟩::⟨.word "f",b⟩::⟨.lp,c⟩::⟨.rp,d⟩::⟨.lc,e⟩::t)
        n [⟨.word "function",a⟩,⟨.word "f",b⟩,⟨.lp,c⟩,⟨.rp,d⟩,⟨.lc,e⟩] u
  | prior : Extracted t n pre u → Extracted (hd::t) n (hd::pre) u

theorem extracted {fuel ts n pre u} (ok : extract fuel ts = some ((n,pre),u)) :
    Extracted ts n pre u := by
  induction fuel generalizing ts pre with
  | zero => cases ok
  | succ fuel ih =>
    unfold extract at ok
    split at ok
    next =>
      obtain ⟨⟨_,_⟩,hit,eq⟩ := unpack ok
      cases eq
      exact .atBody hit
    next => cases ok
    next =>
      obtain ⟨⟨⟨_,_⟩,_⟩,step,eq⟩ := unpack ok
      cases eq
      exact .prior (ih step)

def parseHead : Reader Home := fun ts => do
  let t ← take [.word "var",.word "initialBV",.comma,.word "currentBV"] ts
  match t with
  | ⟨.semi,_⟩::t => pure (.global,t)
  | _ => do
    let t ← take [.comma,.word "varBinding",.semi,.lp,.word "function",.lp,.rp,.lc] t
    pure (.caller,t)

def firstCall : Home → Tokens → Option Tokens
  | .global => take [.word "f",.lp,.rp,.semi]
  | .caller => fun ts => do
    let t ← take [.word "varBinding",.eq,.word "f",.semi,.word "f",.lp,.rp,.semi] ts
    take [.rc,.lp,.rp,.rp,.semi] t

def probe (name : String) (invoke : Bool) : Reader Literal := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name] ts
  let t ← if invoke then take [.lp,.rp] t else pure t
  let (v,t) ← AnnexEval.literal (← take [.comma] t)
  pure (v,← take [.rp,.semi] (AnnexEval.message t))

def finalName : Home → String
  | .global => "f"
  | .caller => "varBinding"

def parse (ts : Tokens) : Option Program := do
  let (home,t) ← parseHead ts
  let ((n,pre),u) ← extract t.length t
  let (b,t) ← AnnexEval.branch (pre ++ u)
  let (left,t) ← probe "initialBV" true (← firstCall home t)
  let (mid,t) ← probe "currentBV" false t
  let (right,t) ← probe (finalName home) true t
  guard t.isEmpty
  pure ⟨home,b,n,left,mid,right⟩

theorem parsed {ts p} (ok : parse ts = some p) :
    ∃ t pre u rest, parseHead ts = some (p.home,t) ∧
    Extracted t p.assigned pre u ∧ AnnexEval.branch (pre ++ u) = some (p.block,rest) ∧
    ∃ a b c, firstCall p.home rest = some a ∧
      probe "initialBV" true a = some (p.first,b) ∧
      probe "currentBV" false b = some (p.current,c) ∧
      probe (finalName p.home) true c = some (p.last,[]) := by
  obtain ⟨⟨_,_⟩,head,ok⟩ := unpack ok
  obtain ⟨⟨⟨_,_⟩,_⟩,hit,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,branch,ok⟩ := unpack ok
  obtain ⟨_,call,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,a,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,b,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,c,ok⟩ := unpack ok
  obtain ⟨_,empty,eq⟩ := unpack ok
  cases eq
  have noneLeft := List.isEmpty_iff.mp (allowed empty)
  cases noneLeft
  exact ⟨_,_,_,_,head,extracted hit,branch,_,_,_,call,a,b,c⟩

end JsProof.Test262.AnnexCapture
