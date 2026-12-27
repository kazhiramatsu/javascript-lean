import Test262DynamicCycleFiles
import Test262DynamicIndirectRead

/-!
Each awaited request has a fresh null-initialized local and a matching catch assignment, followed by a non-null assertion. Reject a shadowed target. The first catch has two additional observations using instanceof and message. The final assertion compares both caught values by identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take name)
open DynamicReuse.Read (literal message)
open Objects.Assign (bind_some_iff)

structure Attempt where
  binding : String
  caught : String
  path : Text
  deriving Repr

def attempt (ts : Tokens) : Option (Attempt × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  let t ← take [.eq,.word "null",.semi,.word "try",.lc,.word "await"] t
  let (path,t) ← literal t
  let (err,t) ← name (← take [.semi,.rc,.word "catch",.lp] t)
  guard (x != err && x != "asyncTest")
  let t ← take [.rp,.lc,.word x,.eq,.word err,.semi,.rc] t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word x,.comma,.word "null"] t
  return (⟨x,err,path⟩,← message t)

def inspect (x : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← DynamicIndirect.comparison [.word x,.word "instanceof",.word "Error"] [.word "true"] ts
  let (.text value,t) ← DynamicIndirect.finalCheck x "message" t | none
  return (value,t)

def same (first next : String) (ts : Tokens) : Option Tokens :=
  DynamicIndirect.comparison [.word next] [.word first] ts

structure Program where
  first : Attempt
  expected : Text
  next : Attempt
  deriving Repr

def parse (ts : Tokens) : Option Program := do
  let t ← DynamicErrored.header ts
  let (one,t) ← attempt t
  let (expected,t) ← inspect one.binding t
  let (two,t) ← attempt t
  guard (one.binding != two.binding)
  let t ← same one.binding two.binding t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨one,expected,two⟩

def script (strict : Bool) (text : String) := Runtime.tokenize strict text >>= parse

structure Parsed (strict : Bool) (text : String) (p : Program) : Prop where
  reads : script strict text = some p
  tokens : ∃ ts u v w x y, Runtime.Lex.Scanned true true (bytes text) ts ∧
    DynamicErrored.header ts = some u ∧ attempt u = some (p.first,v) ∧
    inspect p.first.binding v = some (p.expected,w) ∧ attempt w = some (p.next,x) ∧
    (p.first.binding != p.next.binding) = true ∧
    same p.first.binding p.next.binding x = some y ∧ take [.rc,.rp,.semi] y = some []

theorem both {text p} (ok : script false text = some p) (strict : Bool) : Parsed strict text p := by
  obtain ⟨ts,raw,steps⟩ := bind_some_iff.mp ok
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict text).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,source,steps⟩,?_⟩
  unfold parse at steps
  obtain ⟨u,head,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨a,v⟩,firstTry,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨expected,w⟩,tests,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨b,x⟩,secondTry,steps⟩ := bind_some_iff.mp steps
  obtain ⟨_,diff,steps⟩ := bind_some_iff.mp steps
  obtain ⟨y,eq,steps⟩ := bind_some_iff.mp steps
  obtain ⟨tail,ending,steps⟩ := bind_some_iff.mp steps
  cases tail with
  | cons => cases steps
  | nil =>
    cases steps
    exact ⟨ts,u,v,w,x,y,Runtime.tokenize_sound source,head,firstTry,tests,secondTry,
      DynamicArgument.guard_ok diff,eq,ending⟩

end JsProof.Test262.DynamicCycle
