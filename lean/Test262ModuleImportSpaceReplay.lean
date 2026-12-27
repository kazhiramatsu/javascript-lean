import Test262ModuleImportSpace

/-!
Check the token witness separately from each execution. The grammar's
Script lexical goal is common to both variants. The two executions
still use their own strictness for assignments and callback effects.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleImportSpace

def scanned (g : Goal) : List Modules.File → Option Tokens
  | [] => none
  | root :: _ => Scan.tokenize g root.source

def fromTokens (g : Goal) (ts : Tokens) : List Modules.File → Option Request
  | [] => none
  | root :: deps => do
    guard (decide (Modules.fileFormat root.name = some .javascript))
    let p ← Read.program ts
    Read.resolve g root p deps

theorem graph_tokens {g files ts} (h : scanned g files = some ts) :
    Read.graph g files = fromTokens g ts files := by
  cases files with
  | nil => rfl
  | cons root deps =>
    rw [scanned] at h
    rw [Read.graph,fromTokens,h]
    rfl

def fromCount (g : Goal) (files : List Modules.File) (ts : Tokens) (n : Nat) : Bool :=
  match fromTokens g ts files >>= evaluate with
  | none => false
  | some e => e.passed && decide (e.after.checks = n)

theorem fromCount_sound {g files ts n} (tokens : scanned g files = some ts)
    (ok : fromCount g files ts n = true) : Observes g files n := by
  apply counted_sound
  rw [counted,graph_tokens tokens]
  exact ok

theorem script_goal {files ts} (h : scanned (.script false) files = some ts) (b : Bool) :
    scanned (.script b) files = some ts := by
  cases files <;> exact h

theorem fromCount_both {files ts n} (tokens : scanned (.script false) files = some ts)
    (ordinary : fromCount (.script false) files ts n = true)
    (strictMode : fromCount (.script true) files ts n = true) :
    ∀ b, Observes (.script b) files n := by
  intro b
  cases b
  · exact fromCount_sound tokens ordinary
  · exact fromCount_sound (script_goal tokens true) strictMode

end JsProof.Test262.ModuleImportSpace
