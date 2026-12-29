import Test262AsyncAtomicNotifyRun

/-!
Read the dense array and the destructured single result separately. The same receiver at index zero is mandatory in the final unbounded notify.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicNotify
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncFromSync (take tight textToken)

abbrev lex := AtomicAccess.lex

def elements (l : Layout) : Nat → Read (List Query)
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← AtomicImmediate.query l t
    let t ← take [.dot,.word "value"] t
    match t with
    | ⟨.rb,_⟩::t => pure ([q],t)
    | ⟨.comma,_⟩::⟨.rb,_⟩::t => pure ([q],t)
    | ⟨.comma,_⟩::t =>
      let (qs,t) ← elements l n t
      pure (q::qs,t)
    | _ => none

def claim (route : Route) : Read Assertion := fun t => do
  let t ← AtomicImmediate.same t
  let (i,label,t) ← match route with
    | .single => do pure (0,"`result`",← take [.word "result",.comma] t)
    | .all => do
      let ⟨.number i,_⟩::t ← take [.word "outcomes",.lb] t | none
      guard (i < 1024)
      pure (i,"outcomes[" ++ toString i ++ "]",← take [.rb,.comma] t)
  let (s,t) ← textToken t
  let msg := ascii ("The value of " ++ label ++ " is \"ok\"")
  pure (⟨i,.text s⟩,← take [.comma,.str msg,.rp,.semi] t)

def claims (route : Route) : Nat → Read (List Assertion)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← claim route t
    match t with
    | ⟨.rc,_⟩::tail => pure ([x],tail)
    | _ =>
      let (xs,t) ← claims route n t
      pure (x::xs,t)

def readSubscriptions (l : Layout) : Read (Route × List Query) := fun t => do
  match t with
  | ⟨.word "let",_⟩::tail =>
    let t ← take [.lc,.word "async",.comma,.word "value",.rc,.eq] tail
    let (q,t) ← AtomicImmediate.query l t
    let t ← take [.semi,.word "value",.dot,.word "then",.lp,.word "result"] t
    pure ((.single,[q]),t)
  | _ =>
    let t ← take [.word "Promise",.dot,.word "all",.lp,.lb] t
    let (qs,t) ← elements l (t.length+1) t
    let t ← take [.rp,.dot,.word "then",.lp,.word "outcomes"] t
    pure ((.all,qs),t)

def readProgram : Read Program := fun t => do
  let (env,t) ← AtomicImmediate.header t
  let ((route,qs),t) ← readSubscriptions env.layout t
  let t ← take [.arrow,.lc] (← tight t)
  let (checks,t) ← claims route (t.length+1) t
  let t ← match route with
    | .all => some t
    | .single => take [.comma,.word "$DONE"] t
  let t ← take [.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word env.layout.name] t
  pure (⟨env,route,qs,checks⟩,← take [.comma,.number 0,.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AsyncAtomicNotify
