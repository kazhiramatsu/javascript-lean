import Test262DynamicUnaryOperand
import Test262ModuleAsyncLex

/-!
The original bytes are scanned with the common Script lexer and one additional bitwise token. Recursive descent retains every unary operator, with the shared identifier and decimal rules. Only the specified eight-expression diagnostic and a fresh ordinary data property are admitted to the top-level theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUnary
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open ModuleAsync.Read (take name)
open Objects.Assign (bind_some_iff)

-- No IdentifierName is spelled "~". The extra token cannot be made
-- by a quoted string or the interior of a comment.
def piece (line : Bool) (c : Char) (cs : Input) :=
  if c = '~' then some (Runtime.Lex.Part.symbol (.word "~"),cs)
  else Runtime.Lex.read true line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c :: cs => do
    let (p,more) ← piece line c cs
    let rest ← scan fuel p.after more
    pure (p.emit line rest)

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | step {p : Runtime.Lex.Part} : piece line c cs = some (p,more) →
    Scanned p.after more ts → Scanned line (c::cs) (p.emit line ts)

theorem scanned {fuel line cs ts} (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,tail⟩,part,ok⟩ := bind_some_iff.mp ok
      obtain ⟨rest,more,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .step part (ih more)

structure Binding where
  obj : String
  field : String
  n : Nat
  deriving Repr

def declaration (ts : Tokens) : Option (Binding × Tokens) := do
  let (obj,t) ← name (← take [.word "const"] ts)
  let (field,t) ← name (← take [.eq,.lc] t)
  guard (field != "__proto__")
  let ⟨.number n,_⟩ :: t ← take [.colon] t | none
  return (⟨obj,field,n⟩,← take [.rc,.semi] t)

def operator : Lexeme → Option Operator
  | .word "delete" => some .delete
  | .word "void" => some .discard
  | .word "typeof" => some .typeof
  | .plus => some .positive
  | .minus => some .negative
  | .word "~" => some .invert
  | .bang => some .logical
  | _ => none

def term (b : Binding) : Nat → Tokens → Option (Term × Tokens)
  | 0,_ | _,[] => none
  | _+1,⟨.number 0,_⟩ :: t => some (.zero,t)
  | _+1,⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.object,t)
  | _+1,⟨.word x,_⟩ :: ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: t => do
    guard (x = b.obj ∧ k = b.field)
    pure (.property,t)
  | n+1,tok :: ts => do
    let op ← operator tok.lexeme
    let (e,t) ← term b n ts
    pure (.unary op e,t)

def statement (b : Binding) (ts : Tokens) : Option (Term × Tokens) := do
  let t ← take [.word "import",.lp] ts
  let (e,t) ← term b t.length t
  return (e,← take [.rp,.semi] t)

def series (b : Binding) : Nat → Tokens → Option (List Term)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (e,t) ← statement b ts
    return e :: (← series b fuel t)

inductive Statements (b : Binding) : Tokens → List Term → Prop where
  | nil : Statements b [] []
  | cons : statement b ts = some (e,t) → Statements b t more → Statements b ts (e::more)

theorem statements {b fuel ts xs} (ok : series b fuel ts = some xs) : Statements b ts xs := by
  induction fuel generalizing ts xs with
  | zero => cases ts <;> cases ok;exact .nil
  | succ fuel ih =>
    cases ts with
    | nil => cases ok; exact .nil
    | cons =>
      rw [series] at ok
      obtain ⟨⟨e,t⟩,first,ok⟩ := bind_some_iff.mp ok
      obtain ⟨more,tail,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .cons first (ih tail)
      intro bad; cases bad

def nested : Term :=
  .unary .delete (.unary .discard (.unary .typeof
    (.unary .positive (.unary .negative (.unary .invert (.unary .logical .zero))))))

def operands : List Term :=
  let discard := Term.unary .discard .zero
  [.unary .delete .property,discard,.unary .typeof .object,.unary .positive discard,
    .unary .negative discard,.unary .logical discard,.unary .invert discard,nested]

def script (strict : Bool) (source : String) : Option (Binding × List Term) := do
  let cs ← Runtime.input strict source
  let ts ← scan (cs.length+1) true cs
  let (b,t) ← declaration ts
  return (b,← series b t.length t)

structure Parsed (strict : Bool) (source : String) (b : Binding) : Prop where
  syntaxOk : script strict source = some (b,operands)
  items : ∃ ts t, Scanned true (bytes source) ts ∧ declaration ts = some (b,t) ∧
    Statements b t operands

theorem parsed {source b} (h : script false source = some (b,operands)) (strict : Bool) :
    Parsed strict source b := by
  have allModes : script strict source = some (b,operands) := by
    unfold script at h ⊢
    rw [Runtime.input_eq] at h ⊢
    exact h
  refine ⟨allModes,?_⟩
  unfold script at h
  rw [Runtime.input_eq] at h
  rw [Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨ts,lex,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨d,t⟩,decl,h⟩ := bind_some_iff.mp h
  obtain ⟨items,xs,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨ts,t,scanned lex,decl,statements xs⟩

end JsProof.Test262.DynamicUnary
