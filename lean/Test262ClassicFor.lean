import Test262ClassicForCheck

/-!
Read the entire Script. Preserve the distinction between a literal
test and a reference to a freshly allocated wrapper. The declaration
must match its particular binding, argument type and constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)
open JsProof.Values (Datum Text Number)
open JsProof.Objects (Object Heap)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken lexAll)
open ForOf (initializeVar increment smallNumber)

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.plus,_⟩::⟨.number 0,_⟩::ts => some (.number .posZero,ts)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::ts => some (.number .negZero,ts)
  | ts => do
    let (v,ts) ← Completions.literal ts
    pure (v.datum,ts)

/-- Only same-kind arguments to the three constructors are admitted.
Conversions with observable method calls have no derivation here. -/
def boxNames : Datum → Option (String × String)
  | .number _ => some ("numObj","Number")
  | .flag _ => some ("boolObj","Boolean")
  | .text _ => some ("strObj","String")
  | _ => none

def declaration (ts : Tokens) : Option (Input × String × Tokens) := do
  let ⟨.word name,_⟩ :: ts ← take [.word "var"] ts | none
  let ts ← take [.eq] ts
  match take [.lc,.word "value",.colon] ts with
  | some ts =>
    guard (name = "obj")
    let (b,ts) ← AsyncFromSync.booleanToken ts
    pure (.literal b,name,← take [.rc,.semi] ts)
  | none =>
    let ⟨.word ctor,_⟩ :: ts ← take [.word "new"] ts | none
    let (d,ts) ← literal (← take [.lp] ts)
    let (binding,required) ← boxNames d
    guard (name = binding ∧ ctor = required)
    pure (.wrapped d,name,← take [.rp,.semi] ts)

def condition (ts : Tokens) : Option (Input × Tokens) := do
  let head := take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi]
  match declaration ts with
  | some (x,name,ts) => pure (x,← take [.word name] (← head ts))
  | none =>
    let (v,ts) ← literal (← head ts)
    pure (.primitive v,ts)

def parse (ts : Tokens) : Option Program := do
  let flag := initializeVar "accessed" (.word "false") ts
  let ts ← match flag with
    | some rest => some rest
    | none => initializeVar "count" (.number 0) ts
  let (x,ts) ← condition ts
  let ts ← take [.semi,.rp,.lc] ts
  if flag.isSome then
    let ts ← take [.word "accessed",.eq,.word "true",.semi,.word "break",.semi,.rc,
      .word "assert",.lp,.word "accessed",.comma,.str (ascii "accessed !== true")] ts
    let [] ← take [.rp,.semi] ts | none
    pure ⟨x,.breakOnEntry⟩
  else
    let ts ← increment "count" ts
    let ts ← take [.rc,.word "assert",.dot,.word "sameValue",.lp,.word "count",.comma] ts
    let (wanted,ts) ← smallNumber ts
    let [] ← take [.comma,.str (ascii "count"),.rp,.semi] ts | none
    pure ⟨x,.counter wanted⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

theorem checked {strict src} (ok : Pass strict src) :
    ∃ ts p v h r, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      Created p.input v h ∧ truthy v = p.input.condition ∧
      Execution (machine p.block) [] 1 (before v h) r ∧
      r.state.i = some 0 ∧ r.state.heap = h ∧ r.state.operand = v ∧
      Post p.block r ∧ Returns p.block r.state := by
  obtain ⟨ts,p,tokens,parsed,observed⟩ := ok
  obtain ⟨v,h,r,result⟩ := post observed
  exact ⟨ts,p,v,h,r,tokens,parsed,result⟩

end JsProof.Test262.ClassicFor
