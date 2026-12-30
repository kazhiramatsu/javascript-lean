import Test262ClassEntryStrict
import Test262ClassEntryDefine
import Test262ClassEntryWrite
import Test262ClassEntryRead

/-!
Check the class-body effects at their actual source positions. The Script's mode controls the enclosing var binding only. The member body remains strict in either mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassEntry
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn str ascii hidden)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

def approved : Program → Bool
  | .strict => decide (Strict.world.instanceTest (.object 13) 9 = some true)
  | .define n expected => decide (n = expected)
  | .write label n expected => decide (label = ascii (Write.realm.typeof (.object 8)) ∧ n = expected)

def Effects (strict : Bool) : Program → Prop
  | .strict => Strict.Observed strict
  | .define n expected => Define.Observed strict ∧
    Define.invoke (num n) Define.done = some (.normal (num expected),Define.done) ∧
    Set Define.assign Define.prepared 12 Define.method (.object 14) (.object 12) 2
      (.throwValue Define.self,Define.raised)
  | .write label n expected => Write.Construction strict ∧
    label = ascii (Write.realm.typeof (.object 8)) ∧ Write.Effect (num n) ∧
    Get deny (Write.completed (num n)) 10 Write.id Write.self 1
      (.normal (num expected),Write.completed (num n))

def Observed (strict : Bool) (p : Program) := approved p = true ∧ Effects strict p

theorem evaluated {p} (strict : Bool) (ok : approved p = true) :
    Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | strict => exact Strict.observed strict
  | define n expected =>
    have h : n = expected := of_decide_eq_true ok
    cases h
    exact ⟨Define.observed strict,Define.result _,Define.assignment_differs.1⟩
  | write label n expected =>
    have h : label = ascii (Write.realm.typeof (.object 8)) ∧ n = expected :=
      of_decide_eq_true ok
    cases h.2
    exact ⟨Write.constructed strict,h.1,Write.effect _,get_iff.mpr rfl⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Runtime.Lex.Scanned false false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,AsyncFromSync.scanned scan,parsed,run.1⟩

end JsProof.Test262.ClassEntry
