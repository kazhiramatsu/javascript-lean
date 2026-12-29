import Test262AtomicAccessRun
import Test262NumeralLex

/-!
The limited reader preserves contiguous BigInt suffixes, strict inequality, every argument position and each expected error class. The only admitted diagnostic strings are primitive literals that are evaluated with no hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AsyncFromSync (take textToken tight)

abbrev Read (A : Type) := Tokens → Option (A × Tokens)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '!','='::'='::rest => some (.symbol (.word "!=="),rest)
  | '0','n'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.word "0n"),rest)
  | '1','0'::'n'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.word "10n"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Atomics access token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def opName : String → Option Op
  | "add" => some .add | "sub" => some .sub | "and" => some .band
  | "or" => some .bor | "xor" => some .bxor | "load" => some .load
  | "store" => some .store | "exchange" => some .exchange
  | "compareExchange" => some .compareExchange | "notify" => some .notify
  | "wait" => some .wait | "waitAsync" => some .waitAsync
  | _ => none

theorem operation_names (op : Op) : opName op.name = some op := by cases op <;> rfl

def slotName : String → Option Slot
  | "index" => some .index | "expectedValue" => some .expectedValue
  | "value" => some .value | "replacementValue" => some .replacementValue
  | "count" => some .count | "timeout" => some .timeout
  | _ => none

def argument (receiver : String) (roster : Roster) (poison : Option Slot) : Read Arg
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.word "10n",_⟩::t => some (.bigint 10,t)
  | ⟨.word "0n",_⟩::t => some (.bigint 0,t)
  | ⟨.word "IdxGen",_⟩::t => do
    guard (roster.family = .range)
    pure (.generated,← take [.lp,.word receiver,.rp] t)
  | ⟨.word name,_⟩::t => do
    let s ← poison
    guard (s.name = name)
    pure (.poisoned s,t)
  | _ => none

def arguments (receiver : String) (roster : Roster) (poison : Option Slot) :
    List Slot → Read (List Arg)
  | [],t => some ([],t)
  | _ :: slots,t => do
    let (a,t) ← argument receiver roster poison (← take [.comma] t)
    let (more,t) ← arguments receiver roster poison slots t
    pure (a::more,t)

def prelude : Read Bool := fun t => do
  match t with
  | ⟨.word "assert",_⟩::_ =>
    let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] t
    let t ← take [.word "Atomics",.dot,.word "waitAsync",.comma,.str (ascii "function"),.comma] t
    let (_,t) ← textToken t
    pure (true,← take [.rp,.semi] t)
  | _ => pure (false,t)

def assertion (typeCheck : Bool) (r : Roster) (receiver : String)
    (poison : Option Slot := none) : Read Program := fun t => do
  let err := if r.family = .range then "RangeError" else "TypeError"
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word err,.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "Atomics",.dot] t
  let ⟨.word name,_⟩::t := t | none
  let op ← opName name
  let (args,t) ← arguments receiver r poison op.slots (← take [.lp,.word receiver] t)
  let t ← take [.rp,.semi,.rc] t
  let t ← if typeCheck then do
      let (_,more) ← textToken (← take [.comma] t)
      pure more
    else some t
  pure (⟨r,op,args,typeCheck⟩,← take [.rp,.semi] t)

def varConst : Tokens → Option Tokens
  | ⟨.word "const",_⟩::t | ⟨.word "var",_⟩::t => some t
  | _ => none

def varLetConst : Tokens → Option Tokens
  | ⟨.word "let",_⟩::t => some t
  | t => varConst t

def nonView (typeCheck : Bool) : Read Program := fun t => do
  let t ← take [.word "testWithAtomicsNonViewValues",.lp,.word "function",.lp] t
  let ⟨.word name,_⟩::t := t | none
  guard (name = "view" ∨ name = "nonView")
  let (p,t) ← assertion typeCheck .nonViews name none (← take [.rp,.lc] t)
  pure (p,← take [.rc,.rp,.semi] t)

end JsProof.Test262.AtomicAccess
