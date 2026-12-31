import Test262SmTypedPowerIteration

/-!
Conditional source diagnostic. The actual reader retains each exponent, shift, explicit length and missing length. Require the decisive control expression to give a countermodel on the same input. No unconditional engine theorem follows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPower
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)

open Objects.Compound.Power (Engine Inputs ExactAt)
open TypedArrays.Region (Constructed run Fault Extent)
open Compound.ArithmeticNumber (sum)


def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '*','*'::'='::_ => none
  | '*','*'::rest => some (.symbol (.word "#power"),rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

abbrev Program := List Probe

def suffix (plus : Bool) (ts : Tokens) : Option (Shift × Tokens) := do
  if let some t := take [.number 1] ts then return (if plus then .above else .below,t)
  let t ← take [.word "TA",.dot,.word "BYTES_PER_ELEMENT"] ts
  pure (if plus then .plusWidth else .minusWidth,t)

def shift : Tokens → Option (Shift × Tokens)
  | ⟨.plus,_⟩::t => suffix true t
  | ⟨.minus,_⟩::t => suffix false t
  | t => some (.zero,t)

def power : Tokens → Option (Exponent × Tokens)
  | ⟨.number 31,_⟩::t => some (.signed,t)
  | ⟨.number 32,_⟩::t => some (.unsigned,t)
  | _ => none

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "new",.word "TA",.lp,.word "ab",.comma] (← throws "RangeError" ts)
  let (length,t) := match take [.number 0,.comma] t with
    | some rest => (true,rest)
    | none => (false,t)
  let (x,t) ← power (← take [.number 2,.word "#power"] t)
  let (d,t) ← shift t
  pure (⟨length,x,d⟩,← take [.rp,.rp,.semi] t)

def list : Nat → Tokens → Option Program
  | _,[⟨.rc,_⟩] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← probe t
    pure (p::(← list n t))

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "ab",.eq,.word "new",.word "ArrayBuffer",.lp,.number 0,.rp,.semi] ts
  list 32 (← take [.word "for",.lp,.word "let",.word "TA",.word "of",
    .word "typedArrayConstructors",.rp,.lc] t)

def approved (ps : Program) := decide (leading ∈ ps)

def Runs (ps : Program) :=
  leading ∈ ps ∧ Inputs 2 31 ∧ Inputs 2 32 ∧
  (∀ engine : Engine, Exact engine → Behavior engine ps) ∧
  ¬ Behavior displaced ps

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun first => ⟨first,inputs .signed,inputs .unsigned,fun _ hyp => all hyp _,fails first⟩,
    And.left⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedPower
