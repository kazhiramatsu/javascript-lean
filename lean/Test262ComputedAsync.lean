import Test262ComputedAsyncKeys

/-!
Full source binding and per-assertion operational behavior for the source-available async-arrow profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAsync
open Values (Text)
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Token Kind SourceFunction Program Expression Global Prim)
open Classes.WithComputed.FunctionSource (Part take expected take_source)

open Classes.WithComputed (Prepared Completes sample referenceKey)

def check (p : Program) := p.check

def Effects (p : Program) := p.success

theorem check_iff (p : Program) : check p = true ↔ Effects p :=
  Classes.WithComputed.Program.check_iff p

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




/-- In particular a setter's returned value cannot replace the RHS as the
observed value of an assignment. A getter or method is invoked on the
original receiver along the actual sequence of heap states. -/
theorem Pass.behavior {caller src} (ok : Pass caller src) :
    ∃ header body ts p first final,
      src = script caller (header ++ body) ∧ headerOK header = true ∧
      Scanned false (bytes body) ts ∧ Classes.WithComputed.parse ts = some p ∧
      projected p = some (names ts) ∧ names ts ≠ [] ∧
      Prepared p first ∧ Completes first p.statements final ∧
      ∀ xs a ys, p.statements = xs ++ a :: ys →
        ∃ before after, Completes first xs before ∧
          sample before a = some (a.expected.datum,after) ∧ Completes after ys final := by
  obtain ⟨ts,p,⟨header,body,bind,comment,tok⟩,parsed,first,final,init,run⟩ := ok
  obtain ⟨syntaxResult,keys,nonempty⟩ := parse_iff.mp parsed
  refine ⟨header,body,ts,p,first,final,bind,comment,source tok,syntaxResult,keys,nonempty,
    init,run,?_⟩
  intro xs a ys split
  rw [split] at run
  exact run.at_assertion

/-- A source spelling is not normalized, even if only whitespace differs. -/
theorem spelling_unique {f g : SourceFunction} {a b key}
    (left : referenceKey (.text f.spelling) a = some key)
    (right : referenceKey (.text g.spelling) b = some key) :
    f.spelling = g.spelling := by
  rw [(source_key .empty f).2.2 a,Classes.WithComputed.keyOf] at left
  rw [(source_key .empty g).2.2 b,Classes.WithComputed.keyOf] at right
  split at left <;> cases left
  split at right
  · injection right with h
    injection h with same
    exact same.symm
  · cases right

end JsProof.Test262.ComputedAsync
