import Test262JumpCatchRoute
import Test262ScopeEvalInner
import Test262AsyncFromSyncSyntax

/-!
Parse only a complete named transfer with a mandatory same-line target. EOF permits the missing final semicolon. Unsupported text yields none. Each eval Script starts its own empty set of labels and iteration labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpEval
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (unpack guarded)
open ScopeEval.Inner (code)

structure Context where
  labels : List String := []
  iterations : List String := []

structure Jump where
  again : Bool
  name : String
  deriving Lean.ToExpr

def active (j : Jump) (c : Context) :=
  if j.again then c.iterations else c.labels

def invalid (j : Jump) (c : Context) : Bool :=
  !TryLoop.receives j.name (active j c)

theorem absent_iff {j c} :
    invalid j c = true ↔ j.name ∉ active j c := by
  rw [invalid,← TryLoop.receives_iff]
  cases TryLoop.receives j.name (active j c) <;> simp

def enterEval (_caller : Context) : Context := {}

theorem isolated (j : Jump) (caller : Context) :
    invalid j (enterEval caller) = true := by
  cases j with
  | mk again name => cases again <;> rfl

def enclosing : Context := ⟨["LABEL1"],["LABEL1"]⟩

theorem only_inside (again : Bool) :
    invalid ⟨again,"LABEL1"⟩ enclosing = false ∧
    invalid ⟨again,"LABEL1"⟩ (enterEval enclosing) = true := by
  cases again <;> exact ⟨rfl,rfl⟩

def keyword : Tokens → Option (Bool × Tokens)
  | ⟨.word "break",_⟩::ts => some (false,ts)
  | ⟨.word "continue",_⟩::ts => some (true,ts)
  | _ => none

def endStatement : Tokens → Bool
  | [] | [⟨.semi,_⟩] => true
  | _ => false

def statement (ts : Tokens) : Option Jump := do
  let (again,ts) ← keyword ts
  let tail ← AsyncFromSync.take [.word "LABEL1"] (← AsyncFromSync.tight ts)
  guard (endStatement tail)
  pure ⟨again,"LABEL1"⟩

def decode (text : Text) : Option Jump := do
  guard (text.all (fun u => u < 128))
  guard ((code text).map Char.toNat = text)
  let ts ← Runtime.Lex.scan false (text.length+1) false (code text)
  statement ts

def Parsed (text : Text) (j : Jump) : Prop :=
  text.all (fun u => u < 128) = true ∧ (code text).map Char.toNat = text ∧
  ∃ ts, Runtime.Lex.Scanned false false (code text) ts ∧ statement ts = some j

theorem decoded {text j} (hit : decode text = some j) : Parsed text j := by
  obtain ⟨_,safe,h⟩ := unpack hit
  obtain ⟨_,lossless,h⟩ := unpack h
  obtain ⟨ts,scan,read⟩ := unpack h
  exact ⟨guarded safe,ScopeEval.allowed lossless,_,Runtime.Lex.scan_sound scan,read⟩

theorem exact_target {text j} (hit : decode text = some j) :
    j.name = "LABEL1" ∧ invalid j enclosing = false := by
  obtain ⟨_,_,_,_,read⟩ := decoded hit
  obtain ⟨⟨again,_⟩,_,read⟩ := unpack read
  obtain ⟨_,_,read⟩ := unpack read
  obtain ⟨_,_,read⟩ := unpack read
  obtain ⟨_,_,last⟩ := unpack read
  cases last
  exact ⟨rfl,(only_inside again).1⟩

end JsProof.Test262.JumpEval
