import Test262ModuleSourceAwait

/-!
Script scanner for two diagnostic templates in unreachable branches.
A template has exactly one identifier substitution and a plain ASCII
suffix. Its token has a private prefix unavailable to IdentifierName.
The spelling and all intervening comments are retained in Scanned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRefusal
open JsProof.Test262.Runtime (Tokens Input Lexeme)
open ModuleAsync.Read (take)
open ModuleSourceAwait.Read (beginTest finish)
namespace Lex
open JsProof.Test262.Runtime (Lex.Part)

def suffixText : Input → Option Input
  | [] => none
  | '`' :: more => some more
  | c :: cs => do
    guard (idPart c && c != '$' || c == ' ' || c == ':' || c == '.' || c == '-')
    suffixText cs

def part (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  match c,cs with
  | '`','$' :: '{' :: x :: xs => do
    let (.symbol (.word name), '}' :: tail) ← Runtime.Lex.read true false x xs | none
    guard (Realm.available name)
    return (.symbol (.word ("`" ++ name)),← suffixText tail)
  | _,_ => Runtime.Lex.read true line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,more) ← part line c cs
    let ts ← scan n p.after more
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,more⟩,step,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨rest,tail,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .next step (ih tail)

theorem Scanned.unique {line cs ts us} (h : Scanned line cs ts) (k : Scanned line cs us) :
    ts = us := by
  induction h generalizing us with
  | done => cases k; rfl
  | next a _ ih =>
    cases k with
    | next b tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans b))
      rw [ih tail]

end Lex

structure Program where
  ordinary : String
  phased : String
  multiline : String
  deriving Repr

namespace Read

def failure (x : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩ :: t ← take [.word "throw"] ts | none
  take [.word "Test262Error",.lp,.word ("`" ++ x),.rp,.semi] t

def handler (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.word fn,_⟩ :: ⟨.lp,_⟩ :: ⟨.word x,_⟩ :: t ← take [.word "function"] ts | none
  guard (Realm.available fn && fn != "asyncTest" && Realm.available x)
  let ⟨.word "import",false⟩ :: t ← take [.rp,.lc,.word "return"] t | none
  let ⟨.arrow,false⟩ :: t ← take [.lp,.word x,.rp,.dot,.word "then",.lp,.lp,.rp] t | none
  let t ← failure x (← take [.lc] t)
  let ⟨.word error,_⟩ :: ⟨.arrow,false⟩ :: t ← take [.rc,.comma] t | none
  guard (Realm.available error && error != x)
  let t ← take [.lc,.word "if",.lp,.word error,.word "instanceof",.word "SyntaxError",.rp,.lc] t
  let t ← failure x t
  return (fn,← take [.rc,.rc,.rp,.semi,.rc] t)

def invoke (fn : String) (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.str name,_⟩ :: t ← take [.word "await",.word fn,.lp] ts | none
  return (← Modules.Parse.ascii name,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (fn,t) ← handler ts
  let (a,t) ← invoke fn (← beginTest t)
  let (b,t) ← invoke fn t
  let (c,t) ← invoke fn t
  finish t
  return ⟨a,b,c⟩

def decode (s : String) : Option Program := do
  let input := bytes s
  parse (← Lex.scan (input.length+1) true input)

def Reads (strict : Bool) (s : String) (p : Program) : Prop :=
  ∃ ts, Runtime.input strict s = some (bytes s) ∧ Lex.Scanned true (bytes s) ts ∧ parse ts = some p

theorem decoded {s p} (h : decode s = some p) (strict : Bool) : Reads strict s p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Runtime.input_eq _ _,Lex.scanned scan,read⟩

end Read
end JsProof.Test262.ModuleSourceRefusal
