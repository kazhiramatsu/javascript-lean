import Test262DynamicCoveredScript
import Test262DynamicImportRead

/-!
Parse the exact parenthesized new operand before checking each harness
assertion. An uncovered ImportCall, an omitted RHS or an added argument
list is outside this grammar. The original bytes are consumed to EOF.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCovered
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open DynamicSyntax.Read (arrow)
open Objects.Assign (bind_some_iff)

def operand : Tokens → Option (Atom × Tokens)
  | ⟨.word "import",_⟩ :: ⟨.lp,_⟩ :: ⟨.str [],_⟩ :: ⟨.rp,_⟩ :: t => some (.request,t)
  | ⟨.word "function",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t =>
    some (.function,t)
  | _ => none

def chain : Nat → Tokens → Option (Chain × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← operand ts
    match t with
    | ⟨.rp,_⟩ :: more => pure (.last a,more)
    | ⟨.comma,_⟩ :: more => do
      let (e,tail) ← chain n more
      pure (.before a e,tail)
    | _ => none

def covered (ts : Tokens) : Option (Chain × Tokens) := do
  let t ← take [.word "new",.lp] ts
  chain t.length t

def catches (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let (e,t) ← covered (← take [.lc] (← arrow t))
  -- ASI before a closing brace is allowed without a line terminator.
  let more ← take [.rc,.rp,.semi] (DynamicSyntax.Read.semi t)
  return (.throws e,more)

def typeCheck (ts : Tokens) : Option Probe := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] ts
  let (e,t) ← covered t
  let ⟨.str label,_⟩ :: t ← take [.comma] t | none
  let tail := match t with
    | ⟨.comma,_⟩ :: more => more
    | _ => t
  let [] ← take [.rp,.semi] tail | none
  pure (.typeOf e label)

def decode (ts : Tokens) : Option (List Probe) := do
  let (a,t) ← catches ts
  let (b,t) ← catches t
  let c ← typeCheck t
  return [a,b,c]

def script (strict : Bool) (source : String) : Option (List Probe) := do
  decode (← Runtime.tokenize strict source)

structure Parsed (strict : Bool) (source : String) : Prop where
  syntaxOk : script strict source = some expected
  body : ∃ ts t more,
    Runtime.Lex.Scanned true true (bytes source) ts ∧
    catches ts = some (.throws direct,t) ∧ catches t = some (.throws rightImport,more) ∧
    typeCheck more = some (.typeOf leftImport (DynamicActive.Intrinsic.ascii "object"))

theorem parsed {source} (h : script false source = some expected) (strict : Bool) :
    Parsed strict source := by
  have allModes : script strict source = some expected := by
    cases strict with
    | false => exact h
    | true => rw [script,Runtime.tokenize_strict];exact h
  refine ⟨allModes,?_⟩
  obtain ⟨ts,tokenized,rest⟩ := bind_some_iff.mp allModes
  change decode ts = _ at rest
  unfold decode at rest
  obtain ⟨⟨a,t⟩,first,rest⟩ := bind_some_iff.mp rest
  obtain ⟨⟨b,more⟩,second,rest⟩ := bind_some_iff.mp rest
  obtain ⟨c,third,rest⟩ := bind_some_iff.mp rest
  cases rest
  exact ⟨ts,t,more,Runtime.tokenize_sound tokenized,first,second,third⟩

end JsProof.Test262.DynamicCovered
