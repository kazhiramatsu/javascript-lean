import Test262AtomicTimeoutRun
import Test262AtomicTimeoutChild

/-!
The single-agent comparison reads a literal expectation. Three-agent scripts must compare against the very same NOTIFYCOUNT that selected the waiters. Sorting and both loop bounds are checked on positive counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

open AtomicBatch (Pattern Part loop codeAt bindNat)
open AtomicAgent (host)
open AsyncFromSync (take tight textToken)
open AsyncAtomicPair (annotation)

def namedNan : Tokens → Bool
  | [] => false
  | ⟨.word "NaN",_⟩::_ => true
  | _::t => namedNan t

def identify (t : Tokens) : Option Kind := do
  match t with
  | _::⟨.word "RUNNING",_⟩::_ => pure (if namedNan t then .nan else .negative)
  | _::⟨.word "WAIT_INDEX",_⟩::_ =>
    let u ← bindNat "RUNNING" 1 (← bindNat "WAIT_INDEX" 0 t)
    match u with
    | _::_::_::⟨.number 0,_⟩::_ => pure .zero
    | _::_::_::⟨.number 1,_⟩::_ => pure .one
    | _::_::_::⟨.number 2,_⟩::_ => pure .two
    | _ => none
  | _ => none

def notice : Kind → List Lexeme
  | .negative => [.number 0,.comma,.minus,.number 1]
  | .nan => [.number 0,.comma,.word "NaN"]
  | .zero => [.word "WAIT_INDEX",.comma,.word "NOTIFYCOUNT"]
  | .one | .two => [.number 0,.comma,.word "NOTIFYCOUNT"]

def claim (k : Kind) : Read Nat := fun t => do
  let a ← take ([.word "Atomics",.dot,.word "notify",.lp,.word "i32a",.comma] ++
    notice k ++ [.rp,.comma]) (← AtomicImmediate.same t)
  match k.many,a with
  | false,⟨.number n,_⟩::tail => pure (n,← annotation tail)
  | true,⟨.word "NOTIFYCOUNT",_⟩::tail => pure (k.amount,← annotation tail)
  | _,_ => none

def rangeCheck (start stop : Lexeme) : Read Text := fun t => do
  let u ← take [.word "for",.lp,.word "var",.word "i",.eq,start,.semi,
    .word "i",.word "<",stop,.semi,.word "i"] t
  let v ← take [.increment,.rp,.lc] (← tight u)
  let w ← take [.word "reports",.lb,.word "i",.rb,.comma] (← AtomicImmediate.same v)
  let (s,tail) ← textToken w
  pure (s,← take [.rc] (← annotation tail))

def checks (k : Kind) : Read (List Text) := fun t => do
  let u ← if k.sleeps then take [.word "TIMEOUT",.rp,.semi] (← host "trySleep" t)
    else pure t
  if k.sorted then
    let t ← loop (← take [.word "const",.word "reports",.eq,.lb,.rb,.semi] u)
    let t ← host "getReport" (← take [.word "reports",.dot,.word "push",.lp] t)
    let t ← take [.rp,.rp,.semi,.rc,.word "reports",.dot,.word "sort",.lp,.rp,.semi] t
    let (a,tail) ← rangeCheck (.number 0) (.word "NOTIFYCOUNT") t
    let (b,tail) ← rangeCheck (.word "NOTIFYCOUNT") (.word "NUMAGENT") tail
    pure (List.replicate k.amount a ++ List.replicate (k.ids.length-k.amount) b,tail)
  else AtomicBatch.checks k.layout u

def parse (t : Tokens) : Option Program := do
  let k ← identify t
  let u ← setup k.many k.amount t
  let (_,w) ← launch k.many u
  let r ← AtomicBatch.broadcast k.layout w
  let (n,b) ← claim k r
  let (items,[]) ← checks k b | none
  pure ⟨k,n,items⟩

def Spawned (t : Tokens) (p : Program) (s : Text) :=
  ∃ u w r b, identify t = some p.kind ∧ setup p.kind.many p.kind.amount t = some u ∧
    Started p.kind.many u s w ∧ AtomicBatch.broadcast p.kind.layout w = some r ∧
    claim p.kind r = some (p.claim,b) ∧ checks p.kind b = some (p.reports,[])

theorem consumed (ok : parse t = some p) : ∃ s, Spawned t p s := by
  obtain ⟨_,form,ok⟩ := unpack ok
  obtain ⟨u,header,ok⟩ := unpack ok
  obtain ⟨⟨s,w⟩,kids,ok⟩ := unpack ok
  obtain ⟨r,broad,ok⟩ := unpack ok
  obtain ⟨⟨_,b⟩,count,ok⟩ := unpack ok
  obtain ⟨⟨_,left⟩,read,ok⟩ := unpack ok
  cases left <;> cases ok
  exact ⟨s,u,w,r,b,form,header,started kids,broad,count,read⟩

end JsProof.Test262.AtomicTimeout
