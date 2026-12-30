import Test262HarnessRestoreRead

/-!
Source-linked property restoration. A successful accessor inspection
requires both method values to agree with the original input, including
object identity. Each side comes from an explicit read in the trace.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p u, LexedWith lex strict source ts ∧ parse ts = some p ∧ Executed u p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  cases h : run p with
  | none => rw [approved,h] at ok; cases ok
  | some u => exact ⟨ts,p,u,lexedWith lex bind comment tokens strict,parsed,executed h⟩

theorem equal_references {t id k u} (hit : SameField t id k u) :
    ∃ fresh a b v, DescriptorScripts.snapshot t.h (.object t.id) (asValue t.name) =
      some (.normal (.object fresh),a) ∧
      readKey a fresh k = some (v,b) ∧ readKey b id k = some (v,u.h) := by
  obtain ⟨i,a,x,b,y,obj,left,right,same,_⟩ := hit
  have eq := (Test262.Properties.same_iff x y).mp same
  subst y
  exact ⟨i,a,b,x,obj,left,right⟩

theorem both_methods {s id value u} (ok : Inspected s id value true u) :
    ∃ h t, SameField {s with h} id (key "get") t ∧ SameField t id (key "set") u := by
  obtain ⟨_,h,_,_,rest⟩ := ok
  exact ⟨h,rest⟩

end JsProof.Test262.HarnessRestore
