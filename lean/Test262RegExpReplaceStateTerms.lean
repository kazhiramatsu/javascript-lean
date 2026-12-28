import Test262RegExpReplaceStateRun

/-! Declarations use the shared closure reader with a narrower
set of commands. There are no higher-order callbacks. The named
replacement and its subject are literal primitives. A missing
argument has the actual undefined value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpReplaceState.Parser
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpClosures (Body Request)
open RegExpClosures.Parser (safe)
open RegExpProtocol.Parser (computed)
open BoxedMethod.Parser (literal)

def simple : Body → Bool
  | ⟨[],.raise⟩ | ⟨[],.give (.datum _)⟩ | ⟨[],.give .empty⟩
  | ⟨[],.give (.index _)⟩ => true
  | _ => false

def ordinary : RegExpClosures.Statement → Bool
  | .binding _ (.regexp _) => true
  | .binding _ (.function b) | .update _ b => simple b
  | .binding _ (.object fields) =>
    fields.all (fun (_,entry) => match entry with | .data _ => true | _ => false)
  | .command (.disable _) | .command (.store _ _ (.datum _)) => true
  | .equal (.property ..) (.datum _) => true
  | _ => false

def allowed : RegExpAttributes.Statement → Bool
  | .standard s => ordinary s
  | .define _ _ (.getter b) | .cursor _ b => simple b
  | .define _ _ (.named _) | .define _ _ (.data _) => true
  | _ => false

def base (ts : Tokens) : Option (Statement × Tokens) := do
  let (s,tail) ← RegExpAttributes.Parser.modify ts <|> RegExpAttributes.Parser.named ts
  guard (allowed s)
  return (.base s,tail)

def arguments (name : String) (loan : Bool) : Reader (Request × Datum)
  | .rp :: tail => some ((⟨name,loan,.datum .undef⟩,.undef),tail)
  | ts => do
    let (s,tail) ← literal ts
    match tail with
    | .rp :: rest => return ((⟨name,loan,.datum s⟩,.undef),rest)
    | .comma :: more =>
      let (v,.rp :: rest) ← literal more | none
      return ((⟨name,loan,.datum s⟩,v),rest)
    | _ => none

def call : Reader (Request × Datum)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: .word name :: tail ← computed .replace xs | none
    guard (safe name)
    match tail with
    | .rp :: rest => return ((⟨name,true,.datum .undef⟩,.undef),rest)
    | .comma :: more => arguments name true more
    | _ => none
  | .word name :: xs => do
    guard (safe name)
    let .lp :: tail ← computed .replace xs | none
    arguments name false tail
  | _ => none

end JsProof.Test262.RegExpReplaceState.Parser
