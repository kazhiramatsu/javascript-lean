import Test262MethodTraits
import Test262AsyncFromSyncSyntax

/-! First check a method's .prototype or the failure of new on an
alias. The independently parsed isConstructor call must refer to the
same initial intrinsic method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.MethodTraitProbe
open Constructors (Path HelperReturns)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start)

abbrev lexAll := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

structure Program where
  observation : MethodFacts.Program
  result : Bool
  deriving Lean.ToExpr

def eqStart := take [.word "assert",.dot,.word "sameValue",.lp]

def argument : Reader Bool
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | _ => none

def endOfCall : Tokens → Option Tokens
  | ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: t
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: t => some t
  | _ => none

def path : Reader Path
  | ⟨.word owner,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: rest =>
    some (⟨owner,["prototype",key]⟩,rest)
  | ⟨.word owner,_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: rest => some (⟨owner,[key]⟩,rest)
  | _ => none

def localName (x : String) :=
  Realm.scriptIdentifier x && x != "isConstructor" && x != "assert" && x != "Test262Error"

def fresh : Reader String
  | ⟨.word x,_⟩ :: t => if localName x then some (x,t) else none
  | _ => none

def construct : Reader MethodFacts.Program := fun ts => do
  let (alias,t) ← fresh ts
  let (p,t) ← path (← take [.eq] t)
  let (name,t) ← fresh (← take [.semi,.word "try",.lc,.word "var"] t)
  guard (name != alias)
  let t ← take [.eq,.word "new",.word alias,.semi] t
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] (← start "throw" t) | none
  let t ← take [.plus,.lp,.word name,.rp,.rp,.semi,.rc,.word "catch",.lp] t
  let (caught,t) ← fresh t
  guard (caught != alias && caught != name)
  let t ← eqStart (← take [.rp,.lc] t)
  let (answer,t) ← argument (← take [.word caught,.word "instanceof",.word "TypeError",.comma] t)
  return (⟨p,.construct alias (.native answer)⟩,← take [.rc] (← endOfCall t))

def first : Reader MethodFacts.Program
  | ⟨.word "var",_⟩ :: ts => construct ts
  | ts => do
    let (p,t) ← path (← eqStart ts)
    let t ← take [.dot,.word "prototype",.comma,.word "undefined"] t
    return (⟨p,.prototype⟩,← endOfCall t)

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← first ts
  let t ← eqStart t
  let (method,t) ← path (← take [.word "isConstructor",.lp] t)
  guard (decide (first.path.names = method.names))
  guard (MethodFacts.resolve Properties.standard first).isSome
  let (answer,t) ← argument (← take [.rp,.comma] t)
  let [] ← endOfCall t | none
  return ⟨first,answer⟩

def check (p : Program) :=
  MethodTraits.check p.observation && !p.result

def Verified (p : Program) := MethodTraits.Verified p.observation ∧
  ∃ m, Constructors.Binds (Properties.standard p.observation.path.root)
    p.observation.path.names m ∧ HelperReturns (.method m) p.result

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨initial,probe⟩ := Bool.and_eq_true_iff.mp ok
  have fact := MethodTraits.verified initial
  refine ⟨fact,?_⟩
  obtain ⟨_,m,selected,_⟩ := fact
  refine ⟨m,selected,?_⟩
  rw [Bool.not_eq_true'] at probe
  rw [probe]
  exact Constructors.helper_false _

theorem not_constructor {p} (ok : Verified p) : p.result = false := by
  obtain ⟨_,_,_,probe⟩ := ok
  exact Constructors.helper_exact probe

end JsProof.Test262.MethodTraitProbe
