import Test262ArrowBindingsScript

/-!
ECMA-262 (2025), §§12.8, 15.3. A contiguous ellipsis extends the shared lexer.
The arrow itself has a no-LineTerminator restriction. All formal parameter
names are checked, including duplicates, before the body is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

namespace Scanner
open Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '.','.'::'.'::cs => some (.symbol (.word "..."),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    let rest ← scan n p.after t
    pure (p.emit line rest)

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : piece line c cs = some (p,t) → Scanned p.after t ts →
      Scanned line (c::cs) (p.emit line ts)

theorem scan_sound {n line cs ts} (ok : scan n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,one,rest⟩ := unpack ok
      obtain ⟨us,tail,hit⟩ := unpack rest
      cases Option.some.inj hit
      exact .next one (ih tail)
end Scanner

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Scanner.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "arrow" "invalid arrow function token"

theorem scanned {body ts} (ok : lex body = .ok ts) :
    Scanner.Scanned false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases run : Scanner.scan ((bytes body).length+1) false (bytes body) with
  | none => rw [run] at ok; cases ok
  | some us => rw [run] at ok; cases ok; exact Scanner.scan_sound run

def supportedName : String → Bool
  | "x" | "y" | "v" | "a" | "b" | "val" | "BindingIdentifier" => true
  | name => restricted name

def Params.valid : Params → Bool
  | .empty => true
  | .one x | .fallback x _ | .rest none x => supportedName x
  | .field x _ => x == "x"
  | .pair x y | .rest (some x) y => supportedName x && supportedName y && x != y

def Params.bound (x : String) : Params → Bool
  | .empty => false
  | .one y | .field y _ | .fallback y _ => x == y
  | .pair y z => x == y || x == z
  | .rest hd y => hd.any (· == x) || x == y

namespace Read

def params : Reader Params
  | ⟨.word x,_⟩::t => some (.one x,t)
  | ⟨.lp,_⟩::⟨.rp,_⟩::t => some (.empty,t)
  | ⟨.lp,_⟩::⟨.word x,_⟩::⟨.rp,_⟩::t => some (.one x,t)
  | ⟨.lp,_⟩::⟨.word x,_⟩::⟨.eq,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::t =>
    some (.fallback x n,t)
  | ⟨.lp,_⟩::⟨.lc,_⟩::⟨.word x,_⟩::⟨.eq,_⟩::⟨.number n,_⟩::⟨.rc,_⟩::⟨.rp,_⟩::t =>
    some (.field x n,t)
  | ⟨.lp,_⟩::⟨.word x,_⟩::⟨.comma,_⟩::⟨.word y,_⟩::⟨.rp,_⟩::t =>
    some (.pair x y,t)
  | ⟨.lp,_⟩::⟨.word "...",_⟩::⟨.word y,_⟩::⟨.rp,_⟩::t =>
    some (.rest none y,t)
  | ⟨.lp,_⟩::⟨.word x,_⟩::⟨.comma,_⟩::⟨.word "...",_⟩::⟨.word y,_⟩::⟨.rp,_⟩::t =>
    some (.rest (some x) y,t)
  | _ => none

def head (ts : Tokens) : Option (Params × Tokens) := do
  let (p,⟨.arrow,false⟩::tail) ← params ts | none
  guard (p.valid = true)
  pure (p,tail)

theorem head_iff {ts p tail} : head ts = some (p,tail) ↔
    params ts = some (p,⟨.arrow,false⟩::tail) ∧ p.valid = true := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,read,out⟩ := unpack ok
    cases t with
    | nil => cases out
    | cons token _ =>
      obtain ⟨kind,line⟩ := token
      cases kind <;> try cases out
      cases line with
      | true => cases out
      | false =>
        obtain ⟨_,valid,result⟩ := unpack out
        cases Option.some.inj result
        exact ⟨read,allowed valid⟩
  · rintro ⟨read,valid⟩
    exact repack read (repack (permit valid) rfl)
end Read

end JsProof.Test262.ArrowBindings
