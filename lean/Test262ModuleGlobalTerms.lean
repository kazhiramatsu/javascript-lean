import Test262ModuleGlobalScan

/-!
The only accepted dynamically compiled function returns the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive.Parse
namespace Read

private def dynamic (via : Source) : Reader Source
  | ⟨.lp,_⟩ :: ⟨.str body,_⟩ :: ⟨.rp,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard (body == (bytes "return this;").map Char.toNat)
    return (via,ts)
  | _ => none

def global : Reader Source
  | ⟨.word "fnGlobalObject",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.helper,ts)
  | ⟨.word "new",_⟩ :: ⟨.word "Function",_⟩ :: ts => dynamic .functionNew ts
  | ⟨.word "Function",_⟩ :: ts => dynamic .functionCall ts
  | _ => none

def receiver (ts : Tokens) : Option (Receiver × Tokens) := do
  if let some (via,tail) := global ts then return (.direct via,tail)
  let (x,tail) ← binding ts
  return (.alias x,tail)

def property (ts : Tokens) : Option ((Receiver × String) × Tokens) := do
  let (base,⟨.dot,_⟩ :: ⟨.word key,_⟩ :: tail) ← receiver ts | none
  guard (fresh key)
  return ((base,key),tail)

def capture : Reader Action
  | ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: rhs) ← binding ts | none
    let (via,tail) ← global rhs
    return (.capture x via,← terminate tail)
  | _ => none

def update (ts : Tokens) : Option (Action × Tokens) := do
  let ((base,key),rest) ← property ts
  match rest with
  | ⟨.eq,_⟩ :: ⟨.word "function",_⟩ :: rhs =>
    let (.ordinary (.update x d .undef),tail) ← funBody false false rhs | none
    return (.write base key (.callback x d),← terminate tail)
  | ⟨.eq,_⟩ :: rhs =>
    let (d,tail) ← literal rhs
    return (.write base key (.literal d),← terminate tail)
  | ⟨.addEq,_⟩ :: ⟨.str text,_⟩ :: tail =>
    return (.write base key (.append text),← terminate tail)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: tail =>
    return (.call base key,← terminate tail)
  | _ => none

def same : Reader Action
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => do
    match ts with
    | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "getOwnPropertyDescriptor",_⟩ :: ⟨.lp,_⟩ :: args =>
      let (base,⟨.comma,_⟩ :: ⟨.str key,_⟩ :: ⟨.rp,_⟩ :: ⟨.comma,_⟩ ::
        ⟨.word "undefined",_⟩ :: tail) ← receiver args | none
      let name ← Modules.Parse.ascii key
      guard (allowedCheck name .absent)
      return (.test base name .absent,← closeAssertion tail)
    | _ =>
      let ((base,key),⟨.comma,_⟩ :: rest) ← property ts | none
      let (expected,tail) ← literal rest
      return (.test base key (.same expected),← closeAssertion tail)
  | _ => none

-- A taken branch throws. The expression following throw must start
-- on the same line even when the proof establishes a false guard.
def condition : Reader Action
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let ((base,key),test) ← property ts
    let (required,rest) ← match test with
      | ⟨.bang,_⟩ :: value => do
        let (d,tail) ← literal value
        pure (Check.strict d,tail)
      | _ => pure (Check.falsy,test)
    let ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ ::
      ⟨.word "Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ ::
      ⟨.rc,_⟩ :: tail := rest | none
    return (.test base key required,tail)
  | _ => none

end Read

end JsProof.Test262.ModuleGlobal
