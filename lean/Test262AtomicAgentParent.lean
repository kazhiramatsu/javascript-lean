import Test262AtomicAgentWorkerRead
import Test262AtomicAgentRun

/-!
The parent allocates exactly one buffer, either side of worker creation. The generated code is closed over the earlier numeric and string constants. Report messages are inert strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open AsyncFromSync (take textToken)

def makeView : Read View := fun t => do
  let ⟨.word name,_⟩::t ← take [.word "const"] t | none
  guard (name = "i32a" ∨ name = "i64a")
  let ctor := if name = "i64a" then "BigInt64Array" else "Int32Array"
  let t ← take [.eq,.word "new",.word ctor,.lp,.word "new",.word "SharedArrayBuffer"] t
  let t ← take [.lp,.word ctor,.dot,.word "BYTES_PER_ELEMENT",.star] t
  let (v,t) ← match name,t with
    | "i32a",⟨.number 2,_⟩::more => some (View.short,more)
    | "i32a",⟨.number 4,_⟩::more => some (.cells,more)
    | "i64a",⟨.number 4,_⟩::more => some (.words,more)
    | _,_ => none
  pure (v,← take [.rp,.rp,.semi] t)

def setup : Read (Context × Option View) := fun t => do
  let t ← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] t
  let (env,t) ← header t
  let (prior,t) ← match t with
    | ⟨.word "const",_⟩::_ => do
      let (v,t) ← makeView t
      pure (some v,t)
    | _ => some (none,t)
  pure ((env,prior),← host "start" t)

def afterStart (prior : Option View) : Read View := fun t => do
  let t ← take [.rp,.semi] t
  match prior with
  | some v => pure (v,t)
  | none => makeView t

def broadcast (v : View) : Read Bool := fun t => do
  let t ← take [.word v.name,.rp,.semi] (← host "safeBroadcast" t)
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma,v.literal 1,.rp,.semi]
    (← host "waitUntil" t)
  match t with
  | ⟨.word "$262",_⟩::_ => pure (true,← take [.rp,.semi] (← host "tryYield" t))
  | _ => pure (false,t)

def reportValue (env : Context) : Read Text
  | ⟨.word "value",_⟩::tail => do
    guard (env = .decimal ∨ env = .asBig)
    pure (ascii "42",← take [.dot,.word "toString",.lp,.rp] tail)
  | t => textToken t

def readChecks (env : Context) : Nat → Read (List Text)
  | 0,_ => none
  | n+1,t => do
    match t with
    | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::⟨.word "$262",_⟩::_ =>
      let t ← host "getReport" (← AtomicImmediate.same t)
      let (expected,t) ← reportValue env (← take [.rp,.comma] t)
      let (_,t) ← textToken (← take [.comma] t)
      let (others,t) ← readChecks env n (← take [.rp,.semi] t)
      pure (expected::others,t)
    | _ => pure ([],t)

def notice (v : View) : Read (Option Notice) := fun t => do
  match t with
  | ⟨.word "assert",_⟩::_ =>
    let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word v.name,.comma,.number 0]
      (← AtomicImmediate.same t)
    let (limit,t) ← match t with
      | ⟨.comma,_⟩::tail => do pure (Limit.one,← take [.number 1] tail)
      | _ => some (.omitted,t)
    let ⟨.number expected,_⟩::t ← take [.rp,.comma] t | none
    let (_,t) ← textToken (← take [.comma] t)
    pure (some ⟨limit,expected⟩,← take [.rp,.semi] t)
  | _ => pure (none,t)

def continuation (env : Context) (v : View) (body : Body) : Read Program := fun t => do
  let (hint,t) ← broadcast v t
  let (checks,t) ← readChecks env (t.length+1) t
  let (post,t) ← notice v t
  guard (!checks.isEmpty || post.isSome)
  pure (⟨v,body,hint,checks,post⟩,t)

theorem linked (ok : continuation env v body ts = some (p,tail)) :
    p.view = v ∧ p.code = body := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AtomicAgent
