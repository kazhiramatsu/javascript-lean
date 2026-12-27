import Test262MethodForms

/-! Complete observation sequences. The name of the counter, key
binding, alias, constructor, caught error, saved length and each
intrinsic path is checked at its uses. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.MethodFacts.Parser
open Constructors (Path)

def loopStart (p : Path) : Reader String
  | .word "for" :: .lp :: .word "var" :: .word bound :: .word "in" :: xs => do
    let (q,.rp :: .lc :: body) ← path xs | none
    guard (Realm.scriptIdentifier bound && samePath p q)
    return (bound,body)
  | _ => none

def tick (counter : String) : Tokens → Option Tokens := fun ts => do
  let (name,rest) ← match ts with
    | .lc :: .word name :: .question :: .semi :: .rc :: .rc :: more
    | .word name :: .question :: .semi :: .rc :: more => some (name,more)
    | _ => none
  guard (name = counter)
  return rest

def loop (p : Path) : Reader Action
  | .word "var" :: .word counter :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (Realm.scriptIdentifier counter)
    let (bound,.word "if" :: .lp :: .word name :: .equal true false :: .text key ::
      .rp :: more) ← loopStart p xs | none
    guard (bound ≠ counter ∧ name = bound ∧ key = lengthUnits)
    let ((.variableName id,.arity expected),rest) ← guarded (← tick counter more) | none
    guard (id = counter)
    return (.enumerate expected,rest)
  | ts => do
    let (bound,.word "assert" :: .dot :: .word "notSameValue" :: .lp ::
      .word name :: .comma :: .text key :: tail) ← loopStart p ts | none
    guard (name = bound ∧ key = lengthUnits)
    let .rc :: rest ← close tail | none
    return (.enumerate 0,rest)

def saved (p : Path) (id : String) : Reader Action
  | .word "verifyNotWritable" :: .lp :: xs => do
    let (q,.comma :: .text key :: .comma :: .word "null" :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: .word "return" :: .text _ :: more) ← path xs | none
    guard (samePath p q ∧ key = lengthUnits)
    let rest ← match more with
      | .semi :: .rc :: .rp :: .semi :: rest | .rc :: .rp :: .semi :: rest => some rest
      | _ => none
    let ((.length r,expected),last) ← guarded rest | none
    guard (samePath p r)
    match expected with
    | .binding name =>
      guard (id = name)
      return (.write none,last)
    | .arity n => return (.write (some n),last)
    | _ => none
  | _ => none

def afterOwn (p : Path) : Reader Action
  | .word "var" :: .word id :: .gt :: xs => do
    guard (Realm.scriptIdentifier id)
    let (.length q,.semi :: tail) ← read xs | none
    guard (samePath p q)
    saved p id tail
  | ts => do
    let (pair,rest) ← guarded ts
    match pair with
    | (.length q,.arity n) =>
      guard (samePath p q)
      return (.arity n,rest)
    | (.enumerable q,.flag false) =>
      guard (samePath p q)
      loop p rest
    | (.delete q,.flag true) =>
      guard (samePath p q)
      -- Deleted proves both the returned Boolean and the post-state.
      -- A script may finish after checking just the Boolean.
      if rest.isEmpty then return (.remove,[])
      let ((.own r,.flag false),tail) ← guarded rest | none
      guard (samePath p r)
      return (.remove,tail)
    | _ => none

def handler (alias instanceName : String) : Reader Handler
  | .word "catch" :: .lp :: .word caught :: .rp :: .lc :: xs => do
    guard (Realm.scriptIdentifier caught ∧ caught ≠ alias ∧ caught ≠ instanceName)
    match xs with
    | .word "if" :: .lp :: .word name :: .word "instanceof" :: .word "Test262Error" ::
        .rp :: .word "throw" :: .word repeated :: .semi :: .rc :: rest
    | .word "if" :: .lp :: .word name :: .word "instanceof" :: .word "Test262Error" ::
        .rp :: .lc :: .word "throw" :: .word repeated :: .semi :: .rc :: .rc :: rest =>
      guard (name = caught ∧ repeated = caught)
      return (.rethrowHarness,rest)
    | _ =>
      let ((.instanceOf name,.flag answer),.rc :: rest) ← guarded xs | none
      guard (name = caught)
      return (.native answer,rest)
  | _ => none

def construct (alias : String) : Reader Program := fun ts => do
  guard (Realm.scriptIdentifier alias)
  let (p,.semi :: after) ← path ts | none
  if let .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "new" :: .word name :: rest := after then
    guard (name = alias)
    let tail ← match rest with
      | .semi :: .rc :: more | .lp :: .rp :: .semi :: .rc :: more => some more
      | _ => none
    return (⟨p,.assertThrows alias⟩,← close tail)
  let .word "try" :: .lc :: .word "var" :: .word instanceName :: .gt ::
    .word "new" :: .word name :: xs := after | none
  guard (Realm.scriptIdentifier instanceName ∧ name = alias ∧ instanceName ≠ alias)
  let tail ← match xs with
    | .semi :: more | .lp :: .rp :: .semi :: more => some more
    | _ => none
  -- The method has no [[Construct]]. The failure sentinel following the
  -- initializer is unreachable. Still require a complete harness call.
  let caught ← match tail with
    | .word "Test262Error" :: .dot :: .word "thrower" :: .lp :: .text _ :: .rp ::
        .semi :: .rc :: more => some more
    | _ => throwMessage tail
  let (handling,rest) ← handler alias instanceName caught
  return (⟨p,.construct alias handling⟩,rest)

def observe : Reader Program
  | .word "var" :: .word alias :: .gt :: xs => construct alias xs
  | ts => do
    let (pair,tail) ← guarded ts
    match pair with
    | (.prototype p,.undef) => return (⟨p,.prototype⟩,tail)
    | (.own p,.flag true) =>
      let (action,rest) ← afterOwn p tail
      return (⟨p,action⟩,rest)
    | _ => none

def parse (helper : Bool) (ts : Lex.Tokens) : Option Program := do
  let (p,rest) ← observe (ts.map (·.kind))
  guard (p.action.helper = helper)
  match rest with
  | [] | [.semi] => return p
  | _ => none

end JsProof.Test262.MethodFacts.Parser
