import Test262ScriptReceiverRead

/-!
Ordinary return-this functions require sloppy Script. Generated functions are sloppy irrespective of the caller, while constructors use the allocated receiver in both modes. Standalone Script this never needs dynamic compilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScriptReceiver
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open TopLevel (varProperty)
open GeneratorMeta (hidden fn unpack repack)
open SimpleFormal (Created created)


inductive Mode where
  | plain | sloppy | dynamic
  deriving Repr, Lean.ToExpr

def Mode.allowed : Mode → Bool → Bool
  | .sloppy,s => !s
  | _,_ => true

def approved : Mode → Program → Bool
  | .plain,.scriptThis | .sloppy,.declared false | .dynamic,.declared true => true
  | .dynamic,.compiled setter a b =>
    (interior setter false a).isSome && (interior setter true b).isSome
  | _,_ => false

def Top (strict : Bool) :=
  (TopLevel.Goal.script strict).thisValue 4 = global ∧
  (TopLevel.Goal.script strict).thisValue 4 ≠ .undef ∧
  initial.node 4 = some host

theorem script_this (strict : Bool) : Top strict := ⟨rfl,(by intro bad;cases bad),rfl⟩

def Result (strict : Bool) : Mode → Program → Prop
  | .plain,.scriptThis => Top strict
  | .sloppy,.declared false => strict = false ∧ returned
  | .dynamic,.declared true => BothNew strict
  | .dynamic,.compiled setter a b =>
    Compiled setter false a ∧ Compiled setter true b ∧
      (if setter then CompiledNew strict else CompiledCalls strict)
  | _,_ => False

theorem compiled_result {strict setter a b} :
    approved .dynamic (.compiled setter a b) = true ↔
      Result strict .dynamic (.compiled setter a b) := by
  rw [approved,Result,Bool.and_eq_true,compiled_iff,compiled_iff]
  have ok : if setter then CompiledNew strict else CompiledCalls strict := by
    cases setter
    · exact compiled_calls strict
    · exact compiled_new strict
  exact ⟨fun h => ⟨h.1,h.2,ok⟩,fun h => ⟨h.1,h.2.1⟩⟩


theorem rejects : false = true ↔ False :=
  ⟨fun h => (nomatch h),fun h => False.elim h⟩

theorem approved_iff {mode : Mode} {strict p} (allowed : mode.allowed strict = true) :
    approved mode p = true ↔ Result strict mode p := by
  cases mode with
  | plain =>
    cases p with
    | scriptThis => exact ⟨fun _ => script_this strict,fun _ => rfl⟩
    | declared b => cases b <;> exact rejects
    | compiled => exact rejects
  | sloppy =>
    cases p with
    | scriptThis => exact rejects
    | declared b =>
      cases b
      · have no : strict = false := by cases strict <;> cases allowed; rfl
        exact ⟨fun _ => ⟨no,both_calls⟩,fun _ => rfl⟩
      · exact rejects
    | compiled => exact rejects
  | dynamic =>
    cases p with
    | scriptThis => exact rejects
    | declared b =>
      cases b
      · exact rejects
      · exact ⟨fun _ => constructors strict,fun _ => rfl⟩
    | compiled => exact compiled_result

def Pass (mode : Mode) (strict : Bool) (effective : String) :=
  mode.allowed strict = true ∧
    ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Result strict mode p

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (allowed : mode.allowed strict = true) :
    Pass mode strict (script strict raw) :=
  ⟨allowed,_,_,lexedWith lex bind comment tokens strict,parsed,(approved_iff allowed).mp ok⟩

theorem Pass.replay {mode strict src} (ok : Pass mode strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved mode p = true := by
  obtain ⟨allowed,ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,(approved_iff allowed).mpr e⟩

end JsProof.Test262.ScriptReceiver
