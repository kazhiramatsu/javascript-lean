import Test262ParameterScope
import Test262EvalErrors

/-!
Eval consumes the caller's decoded UTF-16 string as a new complete Script.
This fragment recognizes a valid single var declaration. Failure to scan or
parse it never witnesses a SyntaxError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

abbrev Tokens := ParameterScope.Tokens
abbrev Reader (α : Type) := ParameterScope.Reader α
abbrev lexAll := ParameterScope.lexAll
abbrev Modes := Destructuring.Write.Modes

theorem allowed {p : Prop} [Decidable p] {u : Unit} (h : guard p = some u) : p := by
  by_cases yes : p
  · exact yes
  · simp only [guard,yes] at h; cases h

namespace Inner

structure Declaration where
  name : String
  initial : Option Datum
  deriving Repr, Lean.ToExpr

def code (units : Text) := units.map Char.ofNat

def decode : Tokens → Option Declaration
  | ⟨.word "var",_⟩::⟨.word name,_⟩::ts => do
    guard (Realm.scriptIdentifier name)
    match ts with
    | [⟨.semi,_⟩] => return ⟨name,none⟩
    | ⟨.eq,_⟩::rhs => do
      let (v,[⟨.semi,_⟩]) ← ParameterScope.Read.literal rhs | none
      return ⟨name,some v⟩
    | _ => none
  | _ => none

def parse (units : Text) : Option Declaration := do
  guard (units.all (fun n => n < 128))
  guard ((code units).map Char.toNat = units)
  let ts ← Runtime.Lex.scan false (units.length+1) false (code units)
  decode ts

inductive Statement : Tokens → Declaration → Prop where
  | bare : Realm.scriptIdentifier name = true →
      Statement [⟨.word "var",a⟩,⟨.word name,b⟩,⟨.semi,c⟩] ⟨name,none⟩
  | initialized : Realm.scriptIdentifier name = true →
      ParameterScope.Read.literal rhs = some (v,[⟨.semi,d⟩]) →
      Statement (⟨.word "var",a⟩::⟨.word name,b⟩::⟨.eq,c⟩::rhs) ⟨name,some v⟩

def Parsed (units : Text) (decl : Declaration) : Prop :=
  units.all (fun n => n < 128) = true ∧ (code units).map Char.toNat = units ∧
  ∃ ts, Runtime.Lex.Scanned false false (code units) ts ∧ Statement ts decl

theorem decoded {ts d} (ok : decode ts = some d) : Statement ts d := by
  unfold decode at ok
  split at ok
  · obtain ⟨_,guarded,ok⟩ := Defaults.splitBind ok
    have nameOK := allowed guarded
    split at ok
    · cases ok; exact .bare nameOK
    · obtain ⟨pair,literal,ok⟩ := Defaults.splitBind ok
      split at ok
      · cases ok; exact .initialized nameOK literal
      · cases ok
    · cases ok
  · cases ok

theorem parsed {units decl} (ok : parse units = some decl) : Parsed units decl := by
  rw [parse] at ok
  obtain ⟨_,ascii,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,exactUnits,ok⟩ := Defaults.splitBind ok
  obtain ⟨ts,scanned,read⟩ := Defaults.splitBind ok
  exact ⟨allowed ascii,allowed exactUnits,ts,Runtime.Lex.scan_sound scanned,decoded read⟩

end Inner
end JsProof.Test262.ScopeEval
