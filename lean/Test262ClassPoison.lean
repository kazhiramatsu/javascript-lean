import Test262ClassPoisonHeritage
import Test262ClassPoisonRead
import Test262Source

/-!
The checked outcome quantifies over every getter/setter alias layout in the shared throwing-accessor model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassPoison
open JsProof.Objects
open GeneratorMeta (V key str num flag ascii)
open FunctionAccess (Log Layout property parent poison invoke)
open FunctionNew (Store deny)
open TargetSuper (proto constructor fresh origin)


def approved : Program → Bool
  | .classes _ b c => b.good && c.good
  | .heritage => true

def Effects (strict : Bool) : Program → Prop
  | .classes expr b c => ∀ a, Sequence a expr strict b c
  | .heritage =>
    (∀ a, Heritage.Observed a) ∧
    (∃ ready done, TopLevel.Env.declare ⟨{},[]⟩ (.script strict) (key "D") .variable = some ready ∧
      ready.assign (.script strict) (key "D") (.object 9) = some done ∧
      done.read (.script strict) (key "D") = some (.object 9))

theorem approved_iff (strict : Bool) (p : Program) :
    approved p = true ↔ Effects strict p := by
  cases p with
  | classes expr b c =>
    exact ⟨fun yes a => (sequence_iff ..).mpr yes,fun e => (sequence_iff ..).mp (e FunctionAccess.standard)⟩
  | heritage =>
    exact ⟨fun _ => ⟨Heritage.observed,_,_,rfl,rfl,rfl⟩,fun _ => rfl⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,lexedWith lex bind comment tokens strict,parsed,(approved_iff ..).mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,(approved_iff ..).mpr e⟩

end JsProof.Test262.ClassPoison
