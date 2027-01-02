import JModelModuleRead

/-!
The goal selects the concrete tokenizer on the original supplied text.
An exact tokenizer result must be preserved when the input contract
requires it. Scanning with a different fuel is a separate interface.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.GoalRead
open Test262
open Flow (System Plan Runs)
open Test262.Runtime (Tokens)
abbrev Lexer := String → Option Tokens
variable {W Q R A : Type} {sys : System W Q R} {s t : W}
  {read : Tokens → Option A} {source : String} {a : A} {strict : Bool}

def lex (scan : Lexer) (src : String) : JsProof.Result Tokens :=
  match scan src with
  | some ts => .ok ts
  | none => reject "module-client" "invalid client source"

def readAs (scan : Lexer) (read : Tokens → Option A) (src : String) : Plan W Q R A :=
  decode (lex scan) read src

theorem read_iff {scan : Lexer} : Runs sys (readAs scan read source) s a t ↔
    (scan source >>= read) = some a ∧ s = t := by
  rw [readAs,decode_iff,lex]
  cases scan source with
  | none => exact ⟨fun ⟨_,eq,_⟩ => (nomatch eq),fun h => nomatch h.1⟩
  | some ts =>
    constructor
    · rintro ⟨_,eq,h⟩
      cases eq
      exact h
    · exact fun h => ⟨ts,rfl,h⟩

theorem script_iff :
    Runs sys (readAs (Runtime.tokenize strict) read source) s a s ↔
    ∃ ts, Runtime.tokenize strict source = some ts ∧
      Runtime.Lex.Scanned true true (bytes source) ts ∧ read ts = some a := by
  rw [read_iff,and_iff_left rfl]
  constructor
  · intro h
    obtain ⟨ts,scanned,parsed⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨ts,scanned,Runtime.tokenize_sound scanned,parsed⟩
  · rintro ⟨_,scanned,_,parsed⟩; exact Objects.Assign.bind_some_iff.mpr ⟨_,scanned,parsed⟩

theorem module_iff :
    Runs sys (readAs Modules.tokenizeModule read source) s a s ↔
    ∃ ts, Modules.tokenizeModule source = some ts ∧
      Runtime.Lex.Scanned false true (bytes source) ts ∧ read ts = some a := by
  rw [read_iff,and_iff_left rfl]
  constructor
  · intro h
    obtain ⟨ts,scanned,parsed⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨ts,scanned,Modules.tokenized scanned,parsed⟩
  · rintro ⟨_,scanned,_,parsed⟩; exact Objects.Assign.bind_some_iff.mpr ⟨_,scanned,parsed⟩

end JsProof.JSCert.Registered.GoalRead
