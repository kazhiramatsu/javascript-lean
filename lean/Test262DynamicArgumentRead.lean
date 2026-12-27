import Test262DynamicArgumentExpression

/-!
Read the entire async function and exact asyncTest invocation. Both SameValue checks must refer to the immediately preceding const-bound namespace, and all names introduced at either level of the Script are disjoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync.Read (take sameLine)

structure Start where
  factory : String
  iter : String
  declares : Bool
  expected : Option Nat

def firstStep (iter : String) : Reader (Option Nat)
  | ⟨.word "assert",_⟩ :: ts => do
    let t ← take [.dot,.word "sameValue",.lp,.word iter,.dot,.word "next",.lp,.rp,
      .dot,.word "value",.comma] ts
    let ⟨.number n,_⟩ :: t := t | none
    return (some n,← take [.rp,.semi] t)
  | ts => do
    return (none,← take [.word iter,.dot,.word "next",.lp,.rp,.semi] ts)

def start : Reader (Option Start)
  | ts@(⟨.word "const",_⟩ :: _) => some (none,ts)
  | ts => do
    let (declares,t) := match ts with
      | ⟨.word "let",_⟩ :: t => (true,t)
      | _ => (false,ts)
    let (iter,t) ← ident true t
    let (factory,t) ← ident true (← take [.eq] t)
    let (expected,t) ← firstStep iter (← take [.lp,.rp,.semi] t)
    return (some ⟨factory,iter,declares,expected⟩,t)

def query (strict : Bool) : Reader Query
  | ⟨.word "import",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "await",_⟩ :: ts => do
    let (x,t) ← ident strict ts
    return (.awaitText x,← take [.rp] t)
  | ⟨.word "import",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (e,t) ← expression strict ts
    return (.direct e,← take [.rp] t)
  | ⟨.word "new",_⟩ :: ts => do
    let (ctor,t) ← ident true ts
    return (.construct ctor,← take [.lp,.rp] t)
  | ts => do
    let (fn,t) ← ident true ts
    return (.forward fn,← take [.lp,.rp] t)

def awaited (strict : Bool) (first : Option Start) (ts : Tokens) : Option (Query × Tokens) := do
  let some g := first | query strict ts
  let (x,t) ← ident strict (← take [.word g.iter,.dot,.word "next",.lp] ts)
  let tail ← take [.rp,.dot,.word "value"] t
  return (.resume ⟨g.factory,g.iter,g.declares,g.expected,x⟩,tail)

def claim (ns : String) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word ns,.dot] ts
  let ⟨.word k,_⟩ :: ⟨.comma,_⟩ :: t := t | none
  guard (field k || k == "default")
  let (d,t) ← ModuleLive.Parse.literal t
  return (⟨k,d⟩,← take [.rp,.semi] t)

def segment (strict : Bool) (ts : Tokens) : Option (Segment × Tokens) := do
  let (spec,t) := match overrideOf strict ts with
    | none => (none,ts)
    | some (o,tail) => (some o,tail)
  let (g,t) ← start t
  let (ns,t) ← ident true (← take [.word "const"] t)
  let (operand,t) ← awaited strict g (← take [.eq,.word "await"] t)
  let (first,t) ← claim ns (← take [.semi] t)
  let (second,t) ← claim ns t
  return (⟨spec,ns,operand,first,second⟩,t)

def segments (strict : Bool) : Nat → Reader (List Segment)
  | _,⟨.rc,_⟩ :: t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (first,t) ← segment strict ts
    let (more,tail) ← segments strict n t
    return (first :: more,tail)

def whole (strict : Bool) (ts : Tokens) : Option Program := do
  let (pre,t) ← prelude strict ts.length ts
  let ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: rest := t | none
  let (fn,t) ← ident true rest
  let (body,t) ← segments strict t.length (← take [.lp,.rp,.lc] t)
  let [] ← take [.word "asyncTest",.lp,.word fn,.rp,.semi] t | none
  return ⟨pre,fn,body⟩

def program (strict : Bool) (ts : Tokens) : Option Program := do
  let p ← whole strict ts
  guard p.closed
  return p

def decode (strict : Bool) (source : String) : Option Program := do
  let ts ← Scan.tokenize strict source
  program strict ts

structure Parsed (strict : Bool) (source : String) (p : Program) : Prop where
  input : ∃ ts, Scan.Scanned true (bytes source) ts ∧ program strict ts = some p
  nonempty : p.body.isEmpty = false
  disjoint : Modules.distinct p.bound = true

theorem parsed {strict source p} (ok : decode strict source = some p) :
    Parsed strict source p := by
  unfold decode at ok
  obtain ⟨ts,scanned,syntaxOk⟩ := Objects.Assign.bind_some_iff.mp ok
  have witness : ∃ ts, Scan.Scanned true (bytes source) ts ∧ program strict ts = some p :=
    ⟨ts,Scan.tokenized scanned,syntaxOk⟩
  unfold program at syntaxOk
  obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp syntaxOk
  obtain ⟨_,closed,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  cases rest
  have h := guard_ok closed
  rw [Program.closed,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨witness,h.1,h.2⟩

end JsProof.Test262.DynamicArgument.Read
