import Test262AsyncAtomicImmediateRun

/-!
A dense array literal with no elisions supplies Promise.all. A single
trailing comma is allowed. Each callback and both $DONE branches are consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AsyncFromSync (take tight)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '4','2'::'n'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.word "42n"),rest)
  | _,_ => AtomicAccess.part line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported atomic Promise.all token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def element (l : Layout) : Read Item := fun t => do
  match t with
  | ⟨.word "Atomics",_⟩::⟨.dot,_⟩::⟨.word "store",_⟩::tail =>
    let t ← take [.lp,.word l.name,.comma,.number 0,.comma] tail
    let (x,t) ← match t with
      | ⟨.number 42,_⟩::more => some (Scalar.number 42,more)
      | ⟨.word "42n",_⟩::more => some (.big 42,more)
      | _ => none
    pure (.store x,← take [.rp] t)
  | _ =>
    let (q,t) ← AtomicImmediate.query l t
    pure (.wait q,← take [.dot,.word "value"] t)

def elements (l : Layout) : Nat → Read (List Item)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← element l t
    match t with
    | ⟨.rb,_⟩::t => pure ([x],t)
    | ⟨.comma,_⟩::⟨.rb,_⟩::t => pure ([x],t)
    | ⟨.comma,_⟩::t =>
      let (xs,t) ← elements l n t
      pure (x::xs,t)
    | _ => none

def argument : Read Bool
  | ⟨.word "outcomes",_⟩::t => some (false,t)
  | t => do pure (true,← take [.lp,.lb,.word "outcome",.rb,.rp] t)

def claim (single : Bool) : Read Assertion := fun t => do
  let t ← AtomicImmediate.same t
  let (i,label,t) ← if single then do
      pure (0,"`outcome`",← take [.word "outcome",.comma] t)
    else do
      let ⟨.number i,_⟩::t ← take [.word "outcomes",.lb] t | none
      guard (i < 1024)
      pure (i,"outcomes[" ++ toString i ++ "]",← take [.rb,.comma] t)
  match t with
  | ⟨.number 42,_⟩::tail =>
    let msg := ascii ("The value of " ++ label ++ " is 42")
    pure (⟨i,.number (.ofNat 42)⟩,← take [.comma,.str msg,.rp,.semi] tail)
  | ⟨.word "42n",_⟩::tail =>
    let msg := ascii ("The value of " ++ label ++ " is 42n")
    pure (⟨i,.big 42⟩,← take [.comma,.str msg,.rp,.semi] tail)
  | _ =>
    let (a,t) ← AtomicImmediate.answer label t
    pure (⟨i,.text a.string⟩,t)

def claims (single : Bool) : Nat → Read (List Assertion)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← claim single t
    match t with
    | ⟨.rc,_⟩::tail => pure ([x],tail)
    | _ =>
      let (xs,t) ← claims single n t
      pure (x::xs,t)

def readProgram : Read Program := fun t => do
  let (env,t) ← AtomicImmediate.header t
  let (prior,t) ← AtomicImmediate.directList env.layout (t.length+1) t
  let t ← take [.word "Promise",.dot,.word "all",.lp,.lb] t
  let (items,t) ← elements env.layout (t.length+1) t
  let (single,t) ← argument (← take [.rp,.dot,.word "then",.lp] t)
  let t ← take [.arrow,.lc] (← tight t)
  let (checks,t) ← claims single (t.length+1) t
  let t ← take [.rp,.dot,.word "then",.lp,.word "$DONE"] t
  pure (⟨env,prior,items,checks⟩,← take [.comma,.word "$DONE",.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AsyncAtomicImmediate
