import Test262AtomicCellRun

/-!
Keep the binary literal spelling contiguous and bounded by the safe-integer limit. Local constants are initialized once from literals or already bound constants. Calls require exact slot counts and variable names. The numeric key is the typed array index zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)
open AsyncFromSync (take textToken tight)
open AtomicAccess (Read)

def binary (n : Nat) : Runtime.Input → Option (Nat × Runtime.Input)
  | '0'::tail => binary (n*2) tail
  | '1'::tail => binary (n*2+1) tail
  | tail => if tail.head?.any idPart || n > 9007199254740991 then none else some (n,tail)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '0','b'::tail => do
    guard (tail.head? = some '0' ∨ tail.head? = some '1')
    let (n,t) ← binary 0 tail
    pure (.symbol (.number n),t)
  | '1','n'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.word "1n"),rest)
  | _,_ => AtomicAccess.part line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Atomics cell token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

abbrev Env := List (String × Scalar)

def lookup (name : String) : Env → Option Scalar
  | [] => none
  | (k,v)::more => if name = k then some v else lookup name more

def term (vars : Env) : Read Scalar
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.negativeZero,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => some (.number (-(n:Int)),t)
  | ⟨.plus,_⟩::⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.word "0n",_⟩::t => some (.big 0,t)
  | ⟨.word "1n",_⟩::t => some (.big 1,t)
  | ⟨.word "10n",_⟩::t => some (.big 10,t)
  | ⟨.word name,_⟩::t => do pure (← lookup name vars,t)
  | _ => none

def constants : Nat → Env → Read Env
  | 0,_,_ => none
  | fuel+1,vars,⟨.word "const",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::t => do
    guard (["a","b","c","update","newValue"].contains name)
    guard ((lookup name vars).isNone)
    let (v,t) ← term vars t
    constants fuel ((name,v)::vars) (← take [.semi] t)
  | _+1,vars,t => some (vars,t)

def applyOp (op : AtomicAccess.Op) : List Scalar → Option Step
  | [] => if op = .load then some (.read true) else none
  | [x] => match op with
    | .add => some (.arithmetic false x)
    | .sub => some (.arithmetic true x)
    | .band => some (.bit .band x)
    | .bor => some (.bit .bor x)
    | .bxor => some (.bit .bxor x)
    | .store => some (.write true x)
    | .exchange => some (.exchange x)
    | _ => none
  | [x,y] => if op = .compareExchange then some (.compare x y) else none
  | _ => none

def operands (vars : Env) : Read (List Scalar)
  | ⟨.rp,_⟩::t => some ([],t)
  | ⟨.comma,_⟩::t => do
    let (a,t) ← term vars t
    match t with
    | ⟨.rp,_⟩::t => pure ([a],t)
    | ⟨.comma,_⟩::t =>
      let (b,t) ← term vars t
      pure ([a,b],← take [.rp] t)
    | _ => none
  | _ => none

def cell (name : String) (t : Tokens) :=
  take [.word name,.lb,.number 0,.rb] t

def expression (name : String) (vars : Env) : Read Step := fun t => do
  match t with
  | ⟨.word "Atomics",_⟩::⟨.dot,_⟩::⟨.word method,_⟩::t =>
    let op ← AtomicAccess.opName method
    let t ← take [.lp,.word name,.comma,.number 0] t
    let (args,t) ← operands vars t
    pure (← applyOp op args,t)
  | _ => pure (.read false,← cell name t)

def assertion (name : String) (vars : Env) : Read Call := fun t => do
  let t ← take [.word "assert"] t
  let (objectIs,t) ← match t with
    | ⟨.dot,_⟩::t => do pure (false,← take [.word "sameValue",.lp] t)
    | _ => do pure (true,← take [.lp,.word "Object",.dot,.word "is",.lp] t)
  let (q,t) ← expression name vars t
  let (expected,t) ← term vars (← take [.comma] t)
  let t ← if objectIs then take [.rp] t else some t
  let (_,t) ← textToken (← take [.comma] t)
  let claim := if objectIs then Claim.identity expected else Claim.same expected
  pure (⟨q,claim⟩,← take [.rp,.semi] t)

end JsProof.Test262.AtomicCell
