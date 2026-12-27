import Test262StringSplitScan
import Test262StringSplitRun
import Test262StringCallInputs

/-! The accepted grammar has no captures, flags, executable RegExp
subclasses or return-value-dependent side effects. A single optional
separator binding must be used by name. All receiver declarations use
closed values under the fresh realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringSplit.Parser
open Objects
open Strings.Sticky (Atom Rule Pattern)
open TypedArrayBrands (Reader Tokens)
open Values (Datum Text)

def unit : Nat → Bool
  | c => decide ((48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (65 ≤ c ∧ c ≤ 90) ∨
    c = 32 ∨ c = 44 ∨ c = 58 ∨ c = 45 ∨ c = 95)

def pattern : Text → Option Pattern
  | [] => some .empty
  | [91,97,45,122,93] => some (.rule ⟨.lowercase,false⟩)
  | [92,100] => some (.rule ⟨.decimal,false⟩)
  | [92,115] => some (.rule ⟨.whitespace,false⟩)
  | [92,100,43] => some (.rule ⟨.decimal,true⟩)
  | [92,115,43] => some (.rule ⟨.whitespace,true⟩)
  | [c] => if unit c then some (.rule ⟨.literal c,false⟩) else none
  | [c,43] => if unit c then some (.rule ⟨.literal c,true⟩) else none
  | _ => none

def regexp : Reader Pattern
  | .word "new" :: .word "RegExp" :: .lp :: .text src :: .rp :: xs =>
    do return (← pattern src,xs)
  | .word "new" :: .word "RegExp" :: .lp :: .rp :: xs
  | .word "new" :: .word "RegExp" :: xs => some (.empty,xs)
  | .word token :: xs => do
    let '/' :: cs := bytes token | none
    return (← pattern (cs.map Char.toNat),xs)
  | _ => none

def primitive : Reader Datum
  | .word "void" :: .decimal 0 :: xs => some (.undef,xs)
  | xs => BoxedMethod.Parser.literal xs

def separator (alias : Option (String × Pattern)) : Reader Separator := fun ts => do
  if let some (name,p) := alias then
    let .word used :: rest := ts | none
    guard (name = used)
    return (.regexp p,rest)
  if let some (p,rest) := regexp ts then return (.regexp p,rest)
  let (d,rest) ← primitive ts
  return (.plain d,rest)

def args (alias : Option (String × Pattern)) : Reader (Separator × Datum)
  | .rp :: xs => if alias.isNone then some ((.plain .undef,.undef),xs) else none
  | ts => do
    let (sep,tail) ← separator alias ts
    match tail with
    | .rp :: xs => return ((sep,.undef),xs)
    | .comma :: xs =>
      let (v,.rp :: rest) ← primitive xs | none
      return ((sep,v),rest)
    | _ => none

def receiver : Reader StringCalls.Input
  | .word "new" :: .word "String" :: .semi :: xs =>
    some (.string true (.simple (.atom (.datum (.text [])))),.semi :: xs)
  | ts => do
    let (v,rest) ← StringCalls.Parser.input {} ts
    match v with
    | .plain (.simple _) | .string _ (.simple _) | .list _ => return (v,rest)
    | _ => none

def reference (bound : Option (String × StringCalls.Input)) : Reader StringCalls.Input :=
  fun ts => do
    if let some (name,v) := bound then
      let .word used :: rest := ts | none
      guard (name = used)
      return (v,rest)
    match ts with
    | .lp :: xs =>
      let (v,.rp :: rest) ← receiver xs | none
      return (v,rest)
    | .text s :: rest => return (.plain (.simple (.atom (.datum (.text s)))),rest)
    | .word "String" :: .lp :: _ => receiver ts
    | _ => none

def transfer (name : Option String) : Reader Target
  | .word "Number" :: .dot :: .word "prototype" :: .dot :: .word "split" :: .gt ::
      .word "String" :: .dot :: .word "prototype" :: .dot :: .word "split" :: .semi :: xs =>
    some (.numberPrototype,xs)
  | .word id :: .dot :: .word "split" :: .gt :: .word "String" :: .dot ::
      .word "prototype" :: .dot :: .word "split" :: .semi :: xs =>
    if name = some id then some (.self,xs) else none
  | xs => some (.direct,xs)

def strings : Nat → Reader (List Text)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    match ts with
    | .rb :: xs => return ([],xs)
    | .text t :: .rb :: xs => return ([t],xs)
    | .text t :: .comma :: xs =>
      let (rest,tail) ← strings fuel xs
      return (t :: rest,tail)
    | _ => none

end JsProof.Test262.StringSplit.Parser
