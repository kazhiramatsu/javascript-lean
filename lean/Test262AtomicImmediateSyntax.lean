import Test262AtomicImmediateRun

/-!
The common header binds the exact constructor, variable and allocation size.
Function bodies are constant and a line break after return is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

open AsyncFromSync (take textToken tight)

def Atom.label : Atom → String
  | .noneGiven => "undefined"
  | .null => "null"
  | .off => "false"
  | .zero => "0"
  | .negative => "-1"
  | .stringZero => "\"0\""

def Receiver.label : Receiver → String
  | .valueOf => "valueOf"
  | .toString => "toString"
  | .toPrimitive => "toPrimitive"

def Timeout.suffix : Timeout → String
  | .omitted => ""
  | .literal x => ", " ++ x.label
  | .reference x => ", " ++ x.label

def Query.label (l : Layout) (q : Query) : String :=
  let exp := match q.expected with
    | .number x => toString x
    | .big x => toString x ++ "n"
    | .negativeZero => "-0"
  "Atomics.waitAsync(" ++ l.name ++ ", 0, " ++ exp ++ q.timeout.suffix ++ ").value"

def readAtom : Read Atom
  | ⟨.word "undefined",_⟩::t => some (.noneGiven,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "false",_⟩::t => some (.off,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.minus,_⟩::⟨.number 1,_⟩::t => some (.negative,t)
  | ⟨.str s,_⟩::t => if s = ascii "0" then some (.stringZero,t) else none
  | _ => none

def definition (r : Receiver) : Read (Option Atom) := fun ts => do
  match ts with
  | ⟨.word "const",_⟩::⟨.word name,_⟩::t =>
    if name != r.label then pure (none,ts) else
      let t ← take [.eq,.lc] t
      let t ← if r = .toPrimitive then
        take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
        else take [.word r.label] t
      let t ← take [.lp,.rp,.lc,.word "return"] t
      let (result,t) ← readAtom (← tight t)
      pure (some result,← take [.semi,.rc,.rc,.semi] t)
  | _ => pure (none,ts)

def header : Read Environment := fun t => do
  let (true,t) ← AtomicWaitGate.announce t | none
  let (l,t) ← AtomicWaitGate.readLayout t
  guard (admitted l)
  let (valueOf,t) ← definition .valueOf t
  let (toString,t) ← definition .toString t
  let (toPrimitive,t) ← definition .toPrimitive t
  pure (⟨l,⟨valueOf,toString,toPrimitive⟩⟩,t)

def readTimeout : Read Timeout
  | ⟨.comma,_⟩::t =>
    match t with
    | ⟨.word "valueOf",_⟩::t => some (.reference .valueOf,t)
    | ⟨.word "toString",_⟩::t => some (.reference .toString,t)
    | ⟨.word "toPrimitive",_⟩::t => some (.reference .toPrimitive,t)
    | _ => do
      let (a,more) ← readAtom t
      pure (.literal a,more)
  | t => some (.omitted,t)

def query (l : Layout) : Read Query := fun t => do
  let t ← take [.word "Atomics",.dot,.word "waitAsync",.lp,.word l.name] t
  let t ← take [.comma,.number 0,.comma] t
  let (scalar,t) ← match l.big,t with
    | true,⟨.word "0n",_⟩::more => some (Scalar.big 0,more)
    | false,⟨.number 0,_⟩::more => some (.number 0,more)
    | false,⟨.number 1,_⟩::more => some (.number 1,more)
    | _,_ => none
  let (timeout,t) ← readTimeout t
  pure (⟨scalar,timeout⟩,← take [.rp] t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def answer (label : String) : Read Answer := fun t => do
  let (s,t) ← textToken t
  let a ← if s = ascii "timed-out" then some Answer.timed
    else if s = ascii "not-equal" then some .mismatch else none
  let msg := ascii ("The value of " ++ label ++ " is \"" ++ a.name ++ "\"")
  pure (a,← take [.comma,.str msg,.rp,.semi] t)

def direct (l : Layout) : Read Probe := fun ts => do
  let (q,t) ← query l (← same ts)
  let (expected,t) ← answer (q.label l) (← take [.dot,.word "value",.comma] t)
  pure (⟨q,none,expected⟩,t)

def directList (l : Layout) : Nat → Read (List Probe)
  | 0,_ => none
  | n+1,t => match t with
    | ⟨.word "assert",_⟩::_ => do
      let (p,t) ← direct l t
      let (ps,t) ← directList l n t
      pure (p::ps,t)
    | _ => some ([],t)

end JsProof.Test262.AtomicImmediate
