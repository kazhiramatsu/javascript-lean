import Test262AsyncEvalParamsSyntax

/-!
The ordinary profile excludes arguments as a free script identifier. Here it is an intentional sloppy var binding. A positive grammar checks all decoded eval tokens and permits end-of-input semicolon insertion. A parse failure is never treated as a caught exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams.Inner
inductive Name where
  | arguments | parameter | localVar
  deriving Repr, Lean.ToExpr, DecidableEq

def Name.spelling : Name → String
  | .arguments => "arguments"
  | .parameter => "p"
  | .localVar => "local"

structure Declaration where
  name : Name
  initial : Option Text
  deriving Repr, Lean.ToExpr, DecidableEq

def name : String → Option Name
  | "arguments" => some .arguments
  | "p" => some .parameter
  | "local" => some .localVar
  | _ => none

def initializer : Tokens → Option (Option Text)
  | [] | [⟨.semi,_⟩] => some none
  | [⟨.eq,_⟩,⟨.str s,_⟩] | [⟨.eq,_⟩,⟨.str s,_⟩,⟨.semi,_⟩] => some (some s)
  | _ => none

def decode : Tokens → Option Declaration
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: rest => do
    return ⟨← name x,← initializer rest⟩
  | _ => none

def parse (text : Text) : Option Declaration := do
  guard ((text.map Char.ofNat).map Char.toNat = text)
  decode (← Runtime.Dynamic.lex text)

def Parsed (text : Text) (decl : Declaration) : Prop :=
  (text.map Char.ofNat).map Char.toNat = text ∧ text.all (· < 128) = true ∧
  ∃ ts, Runtime.Lex.Scanned true true (text.map Char.ofNat) ts ∧ decode ts = some decl

theorem parsed {text : Text} {decl : Declaration} (h : parse text = some decl) :
    Parsed text decl := by
  unfold parse at h
  obtain ⟨_,same,h⟩ := AsyncEdge.bind_some h
  obtain ⟨ts,scan,read⟩ := AsyncEdge.bind_some h
  obtain ⟨ascii,scanned⟩ := Runtime.Dynamic.scanned scan
  exact ⟨AsyncEdge.guard_true same,ascii,ts,scanned,read⟩

end JsProof.Test262.AsyncEvalParams.Inner
