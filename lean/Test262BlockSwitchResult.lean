import Test262BlockRedeclare

/-!
Diagnostics for a selected CaseClause or DefaultClause with a single function.
Distinguish ECMAScript language values, empty, and Annex B's literal unused.
The existing switch heap semantics is independent of this distinction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.BlockSwitchResult

open BlockRedeclare
open GeneratorMeta (V)
open Completions.Flow (chooseCases)
open JsProof.Test262.Runtime (Tokens)

/-- An auxiliary specification type. Neither sentinel is a language value. -/
inductive Payload where
  | empty
  | unused
  | language (v : V)

/-- §15.2.6 and, on a web-compatible host, Annex B.3.2.2.
The latter says "Return unused" after the global assignment. -/
def declaration (strict : Bool) : Payload :=
  if strict then .empty else .unused

/-- §14.12.2. The last nonempty result replaces V, initially undefined. -/
def update (old : V) : Payload → Payload
  | .empty => .language old
  | r => r

def caseValue (strict : Bool) := update .undef (declaration strict)

/-- Only ECMAScript language values inhabit the operation's declared
normal result type. This intentionally exposes the Annex B boundary. -/
def Normal (strict : Bool) (v : V) := caseValue strict = .language v

theorem normal_iff (strict : Bool) (v : V) :
    Normal strict v ↔ strict = true ∧ v = .undef := by
  cases strict
  · constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  · constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

theorem no_function (strict : Bool) :
    ¬ Normal strict fnValue := by
  intro h
  cases (normal_iff strict fnValue |>.mp h).2

/-- A *conditional* interpretation, treating unused as empty only at
this point. Even this interpretation cannot yield the function value. -/
theorem if_empty (project : Payload → Payload)
    (h : project .unused = .empty) :
    update .undef (project (declaration false)) = .language .undef ∧
    update .undef (project (declaration false)) ≠ .language fnValue := by
  change project (declaration false) = .empty at h
  rw [h]
  exact ⟨rfl,fun bad => by cases bad⟩

/-- Both heaps are obtained without using the older projection of
unused to empty. Only the sloppy Script publishes the original function. -/
structure Effects (strict fallback : Bool) : Prop where
  chosen : chooseCases (.bool true) [clause fallback] = [clause fallback]
  ran : executeSwitch strict fallback = some (post strict (.branch fallback))
  pair : Pair "g" (post strict (.branch fallback))
  global : own (post strict (.branch fallback)) "g" =
    if strict then none else some (data fnValue)
  boundary : caseValue strict =
    if strict then .language .undef else .unused
  excluded : ¬ Normal strict fnValue

theorem effects (strict fallback : Bool) : Effects strict fallback := by
  obtain ⟨chosen,pair,global⟩ := switched strict fallback
  exact ⟨chosen,finished strict (.branch fallback),pair,global,
    by cases strict <;> rfl,no_function strict⟩

def parse (ts : Tokens) : Option Bool :=
  match BlockRedeclare.parse ts with
  | some (.branch fallback) => some fallback
  | _ => none

theorem parsed_iff {ts fallback} :
    parse ts = some fallback ↔ BlockRedeclare.Read.script ts = some (.branch fallback,[]) := by
  rw [← BlockRedeclare.parse_iff]
  unfold parse
  cases BlockRedeclare.parse ts with
  | none => constructor <;> intro h <;> cases h
  | some p => cases p <;> constructor <;> intro h <;> cases h <;> rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts fallback, LexedWith BlockRedeclare.lex strict src ts ∧
    BlockRedeclare.Read.script ts = some (.branch fallback,[]) ∧ Effects strict fallback

theorem pass_both {raw header body : String} {ts fallback}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BlockRedeclare.lex body = .ok ts) (parsed : parse ts = some fallback)
    (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,fallback,lexedWith BlockRedeclare.lex bind comment tokens strict,
    parsed_iff.mp parsed,effects strict fallback⟩

theorem replay {strict src} (h : Pass strict src) :
    ∃ ts fallback, LexedWith BlockRedeclare.lex strict src ts ∧
      parse ts = some fallback ∧ Effects strict fallback := by
  obtain ⟨ts,fallback,lexed,syntaxOk,ran⟩ := h
  exact ⟨ts,fallback,lexed,parsed_iff.mpr syntaxOk,ran⟩

end JsProof.Test262.BlockSwitchResult
