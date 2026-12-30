import Test262SmStrictPropertiesKeys

/-!
Re-lex each ordinary Function body between its LF fences with the decimal scanner, preserving the body's complete byte spelling. Only the injected raw directive is recognized at the front. Empty accessor bodies cannot have a direct super call or a private binding. Getter and setter arities are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictProperties
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open Values (Number)
open SmStrictSyntax (Request Probe)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece
abbrev Program := SmStrictSyntax.Program
abbrev parse := SmStrictSyntax.parse

open SmStrictSyntax (block directive)

def key : Lex.Tokens → Option (Key × Lex.Tokens)
  | ⟨.word x,_,_⟩::t => some (.literal (ascii x),t)
  | ⟨.text s,_,_⟩::t => some (.literal s,t)
  | ⟨.decimal n,_,_⟩::t => some (.number n 0,t)
  | ⟨.fraction m e,_,_⟩::t => some (.number m e,t)
  | ⟨.lb,_,_⟩::⟨.text s,_,_⟩::⟨.rb,_,_⟩::t => some (.computed s,t)
  | _ => none

def define (ts : Lex.Tokens) : Option (Item × Lex.Tokens) := do
  let (k,t) ← key ts
  match t with
  | ⟨.colon,_,_⟩::⟨.decimal _,_,_⟩::rest => some (⟨.data,k⟩,rest)
  | _ =>
    let (n,t) ← key t
    match ts,t with
    | ⟨.word "get",_,_⟩::_,⟨.lp,_,_⟩::⟨.rp,_,_⟩::⟨.lc,_,_⟩::⟨.rc,_,_⟩::r =>
      some (⟨.getter,n⟩,r)
    | ⟨.word "set",_,_⟩::_,⟨.lp,_,_⟩::⟨.word "q",_,_⟩::⟨.rp,_,_⟩::⟨.lc,_,_⟩::⟨.rc,_,_⟩::r =>
      some (⟨.setter,n⟩,r)
    | _,_ => none

def fields : Nat → Lex.Tokens → Option (List Item)
  | 0,_ => none
  | _+1,[⟨.rc,_,_⟩,⟨.rp,_,_⟩] => some []
  | n+1,t => do
    let (f,t) ← define t
    match t with
    | [⟨.rc,_,_⟩,⟨.rp,_,_⟩] => some [f]
    | ⟨.comma,_,_⟩::tail => pure (f::(← fields n tail))
    | _ => none

def object : Lex.Tokens → Option (List Item)
  | ⟨.lp,_,_⟩::⟨.lc,_,_⟩::t => fields (t.length+1) t
  | _ => none

def decode (s : Text) (ts : Lex.Tokens) : Option (List Item) :=
  if Text.equal (s.take directive.length) directive then
    match ts with
    | ⟨.text _,_,_⟩::⟨.semi,_,_⟩::t => object t
    | _ => none
  else object ts

def raw (s : Text) := String.ofList (SmGeneratorSyntax.code (block s))

def analyze (s : Text) : Option (List Item) := do
  guard ((block s).all (fun u => u < 128))
  guard ((bytes (raw s)).map Char.toNat = block s)
  let ts ← (Lex.lexAll (raw s)).toOption
  decode s ts

def Parsed (s : Text) (items : List Item) :=
  (block s).all (fun u => u < 128) = true ∧ (bytes (raw s)).map Char.toNat = block s ∧
    ∃ ts, Lex.lexAll (raw s) = .ok ts ∧ decode s ts = some items

theorem analyzed {s xs} : analyze s = some xs ↔ Parsed s xs := by
  constructor
  · intro ok
    obtain ⟨_,a,b⟩ := unpack ok
    obtain ⟨_,c,rest⟩ := unpack b
    obtain ⟨ts,d,last⟩ := unpack rest
    refine ⟨guarded a,?_,ts,?_,last⟩
    · by_cases h : (bytes (raw s)).map Char.toNat = block s
      · exact h
      · rw [guard,ite_eq_right h] at c;cases c
    · cases h : Lex.lexAll (raw s) <;> rw [h] at d <;> cases d <;> rfl
  · rintro ⟨a,b,ts,h,last⟩
    unfold analyze
    rw [guard,ite_eq_left a,guard,ite_eq_left b,h]
    exact last

end JsProof.Test262.SmStrictProperties
