import Test262DynamicErroredSeries
import Test262DynamicReuseRead

/-!
Read every awaited assertion in order. Require the same decoded specifier, an unbroken arrow and a complete, nonempty function body. Reject a line terminator between throw and its operand in the separate dependency.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine)
open DynamicReuse.Read (literal message)
open Objects.Assign (bind_some_iff)

structure Program where
  path : Text
  more : Nat
  deriving Repr

def header (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "asyncTest",.lp,.word "async"] ts
  guard (sameLine ts)
  take [.word "function",.lp,.rp,.lc] ts

def assertionCall (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,.word "Error",
    .comma,.lp,.rp] ts
  let (path,t) ← literal (← DynamicSyntax.Read.arrow ts)
  return (path,← message t)

def repeated (path : Text) (ts : Tokens) : Option Tokens := do
  let (other,t) ← assertionCall ts
  guard (decide (other = path))
  return t

theorem repeated_same {path ts t} (h : repeated path ts = some t) :
    assertionCall ts = some (path,t) := by
  unfold repeated at h
  obtain ⟨⟨other,u⟩,first,h⟩ := bind_some_iff.mp h
  obtain ⟨_,eq,h⟩ := bind_some_iff.mp h
  cases h
  cases of_decide_eq_true (DynamicArgument.guard_ok eq)
  exact first

def rest (path : Text) : Nat → Tokens → Option Nat
  | 0,_ => none
  | n+1,ts => match ts with
    | [⟨.rc,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some 0
    | _ => do
      let t ← repeated path ts
      return (← rest path n t) + 1

inductive Sequence (path : Text) : Tokens → Nat → Prop where
  | endBody (a b c) : Sequence path [⟨.rc,a⟩,⟨.rp,b⟩,⟨.semi,c⟩] 0
  | step {ts t n} : assertionCall ts = some (path,t) →
      Sequence path t n → Sequence path ts (n+1)

theorem read_rest {path fuel ts n} (h : rest path fuel ts = some n) : Sequence path ts n := by
  induction fuel generalizing ts n with
  | zero => cases h
  | succ d ih =>
    unfold rest at h
    split at h
    · cases h; exact .endBody _ _ _
    · obtain ⟨t,first,h⟩ := bind_some_iff.mp h
      obtain ⟨_,more,h⟩ := bind_some_iff.mp h
      cases h
      exact .step (repeated_same first) (ih more)

def parse (ts : Tokens) : Option Program := do
  let h ← header ts
  let (path,t) ← assertionCall h
  let t ← repeated path t
  return ⟨path,← rest path (t.length+1) t⟩

def script (strict : Bool) (text : String) := Runtime.tokenize strict text >>= parse

structure Caller (strict : Bool) (text : String) (p : Program) : Prop where
  read : script strict text = some p
  calls : ∃ ts t, Runtime.Lex.Scanned true true (bytes text) ts ∧
    header ts = some t ∧ Sequence p.path t (p.more+2)

theorem both {text p} (read : script false text = some p) (strict : Bool) :
    Caller strict text p := by
  obtain ⟨ts,scanned,h⟩ := bind_some_iff.mp read
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact scanned
    | true => exact (Runtime.tokenize_strict text).trans scanned
  refine ⟨bind_some_iff.mpr ⟨_,source,h⟩,?_⟩
  unfold parse at h
  obtain ⟨t,head,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨path,u⟩,first,h⟩ := bind_some_iff.mp h
  obtain ⟨v,second,h⟩ := bind_some_iff.mp h
  obtain ⟨_,restOk,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨ts,t,Runtime.tokenize_sound source,head,.step first
    (.step (repeated_same second) (read_rest restOk))⟩

def throwing : Tokens → Option Text
  | [⟨.word "throw",_⟩,⟨.word "new",false⟩,⟨.word "Error",_⟩,
      ⟨.lp,_⟩,⟨.str text,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some text
  | _ => none

def dependency (source : String) := Modules.tokenizeModule source >>= throwing

def Throws (source : String) (msg : Text) : Prop :=
  ∃ a b c d e f, Runtime.Lex.Scanned false true (bytes source)
    [⟨.word "throw",a⟩,⟨.word "new",false⟩,⟨.word "Error",b⟩,
      ⟨.lp,c⟩,⟨.str msg,d⟩,⟨.rp,e⟩,⟨.semi,f⟩]

theorem reads_throw {text msg} (ok : dependency text = some msg) : Throws text msg := by
  obtain ⟨ts,source,h⟩ := bind_some_iff.mp ok
  unfold throwing at h
  split at h
  · cases h; exact ⟨_,_,_,_,_,_,Modules.tokenized source⟩
  · cases h

end JsProof.Test262.DynamicErrored
