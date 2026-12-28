import Test262ForwardReceiverRun

/-! Closed literals, safe receiver keys and a zero-parameter function
body. A nested source supplied to eval or Function is scanned from its
actual string argument, preserving line breaks after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardReceiver
open BoundInvocation (Input Reader identifier safeReturn scalar)
open Values (Text Datum)

def freshKey (s : String) : Bool :=
  identifier s && DescriptorScripts.functionKey (Assignments.ascii s) &&
  !["prototype","toFixed","toPrecision","toExponential",
    "at","charAt","charCodeAt","codePointAt","concat","endsWith","includes","indexOf",
    "isWellFormed","lastIndexOf","localeCompare","match","matchAll","normalize",
    "padEnd","padStart","repeat","replace","replaceAll","search","slice","split",
    "startsWith","substring","toLocaleLowerCase","toLocaleUpperCase","toLowerCase",
    "toUpperCase","toWellFormed","trim","trimStart","trimEnd","trimLeft","trimRight",
    "anchor","big","blink","bold","fixed","fontcolor","fontsize","italics","link",
    "small","strike","sub","substr","sup"].contains s

def fromAscii (xs : Text) : Option String := do
  guard (xs.all (fun c => c < 128))
  return String.ofList (xs.map Char.ofNat)

def inner (xs : Text) : Option Input := do
  guard (xs.all (fun c => c < 128))
  let ts ← Runtime.Lex.scan false (xs.length + 1) true (xs.map Char.ofNat)
  guard (safeReturn ts)
  return ts.map Runtime.Token.lexeme

theorem restored {xs : Text} {ys : Input} (ok : inner xs = some ys) :
    ∃ ts, Runtime.Lex.Scanned false true (xs.map Char.ofNat) ts ∧
      safeReturn ts = true ∧ ts.map Runtime.Token.lexeme = ys := by
  obtain ⟨_,step⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨ts,scan,finish⟩ := Objects.Assign.bind_some_iff.mp step
  obtain ⟨safe,h⟩ := DescriptorScripts.guard_then.mp finish
  cases h
  exact ⟨ts,Runtime.Lex.scan_sound scan,safe,rfl⟩

def field : Reader String
  | .dot :: .word k :: rest => do
    guard (freshKey k)
    return (k,rest)
  | .lb :: .str xs :: .rb :: rest => do
    let k ← fromAscii xs
    guard (freshKey k)
    return (k,rest)
  | _ => none

def assignment (origin : Origin) : Reader Target
  | .word "this" :: ts => do
    let (k,.eq :: after) ← field ts | none
    let (value,tail) ← scalar after
    match tail with
    | .semi :: .word "return" :: .word "this" :: .semi :: more =>
      return (⟨origin,k,value,true⟩,more)
    | .semi :: .word "return" :: .word "this" :: more =>
      return (⟨origin,k,value,true⟩,more)
    | .semi :: more => return (⟨origin,k,value,false⟩,more)
    | _ => return (⟨origin,k,value,false⟩,tail)
  | _ => none

def literal (origin : Origin) : Reader Target
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (b,.rc :: rest) ← assignment origin xs | none
    return (b,rest)
  | _ => none

def compiled : Reader Target
  | .word "Function" :: .lp :: .str src :: .rp :: ts => do
    let (b,[]) ← assignment .compiled (← inner src) | none
    return (b,ts)
  | _ => none

def named : Reader (Option Target)
  | .word "var" :: .word x :: .eq :: .word "function" :: rest => do
    let (t,.semi :: tail) ← literal (.alias x) (.word "function" :: rest) | none
    return (some t,tail)
  | ts => some (none,ts)

def target (held : Option Target) : Reader Target
  | .lp :: ts => do
    guard held.isNone
    let (t,.rp :: tail) ← literal .literal ts | none
    return (t,tail)
  | .word "new" :: ts => do guard held.isNone; compiled ts
  | .word x :: ts => do
    match held with
    | none => compiled (.word x :: ts)
    | some b =>
      let .alias name := b.origin | none
      guard (name == x)
      return (b,ts)
  | _ => none

def seed : Reader Seed
  | .lc :: .rc :: ts => some (.object,ts)
  | .word "Function" :: .lp :: .rp :: ts => some (.function,ts)
  | .word "new" :: .word "String" :: .lp :: .str s :: .rp :: ts => some (.boxed (.text s),ts)
  | .word "new" :: .word "Number" :: .lp :: .number n :: .rp :: ts =>
    some (.boxed (.number (.ofNat n)),ts)
  | .word "new" :: .word "Boolean" :: .lp :: .word "true" :: .rp :: ts =>
    some (.boxed (.flag true),ts)
  | .word "new" :: .word "Boolean" :: .lp :: .word "false" :: .rp :: ts =>
    some (.boxed (.flag false),ts)
  | ts => do
    let (v,after) ← scalar ts
    return (.literal v,after)

def subject (ts : Input) : Option (Option (String × Seed) × Input) :=
  match ts with
  | .word "var" :: .word x :: .eq :: rest =>
    match seed rest with
    | some (s,.semi :: tail) => some (some (x,s),tail)
    | _ => some (none,ts)
  | _ => some (none,ts)

end JsProof.Test262.ForwardReceiver
