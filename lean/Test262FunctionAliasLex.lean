import Test262FunctionAliasRun
import Test262FunctionReturnFields

/-!
The local lexer adds only D.DD, a single digit on the left and two to the right. A dot-containing numeric spelling is never an identifier and is accepted only by the scalar reader. Additional digits or an adjoining identifier prevent tokenization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open ObjectArgument (Scalar)
open GeneratorMeta (unpack)

def valid (n a b : Char) := digit n && digit a && digit b

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) := do
  match cs with
  | '.'::a::b::more =>
    if valid c a b then
      guard (!more.head?.any (fun d => idPart d || d == '\\'))
      pure (.symbol (.word (String.ofList [c,'.',a,b])),more)
    else ForInGuard.piece line c cs
  | _ => ForInGuard.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "ordinaryAlias" "unsupported function argument token"

def decode (d : Char) := d.toNat - 48

def cents (s : String) : Option Nat := do
  let [n,'.',a,b] := bytes s | none
  guard (valid n a b)
  pure (decode n * 100 + decode a * 10 + decode b)

theorem cents_shape {s v} (ok : cents s = some v) :
    ∃ n a b, bytes s = [n,'.',a,b] ∧ valid n a b = true ∧
      v = decode n * 100 + decode a * 10 + decode b := by
  unfold cents at ok
  split at ok
  · obtain ⟨_,checked,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,_,by assumption,ScopeEval.allowed checked,rfl⟩
  · cases ok

theorem no_suffix {n a b d} (digits : valid n a b = true) (id : idPart d = true) (line tail) :
    piece line n ('.'::a::b::d::tail) = none := by
  have hit : (d::tail).head?.any (fun q => idPart q || q == '\\') = true := by
    change (idPart d || d == '\\') = true
    rw [id]
    rfl
  rw [piece,ite_eq_left digits,hit]
  rfl

def scalar : Tokens → Option (Scalar × Tokens)
  | ⟨.number n,_⟩::ts => some (.num n,ts)
  | ⟨.str s,_⟩::ts => some (.str s,ts)
  | ⟨.word s,_⟩::ts => do pure (.cents (← cents s),ts)
  | _ => none

end JsProof.Test262.FunctionAlias
