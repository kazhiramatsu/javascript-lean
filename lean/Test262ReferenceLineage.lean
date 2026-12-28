import Test262ReferenceLineageRead

/-!
Each accepted source has exact observations for both choices of the normative optional legacy accessor. The ordinary Script and its strict variant use the same AST and compare all source expectations in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceLineage
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)


def Matches (strict legacy : Bool) : Program → Prop
  | .replace xs => replacement strict legacy = some (xs,endHeap legacy)
  | .brands xs => instances strict legacy = some (xs,objectHeap legacy)
  | .pair => constructors strict legacy = some (ctorHeap legacy)
  | .math => math strict legacy = some (errorHeap legacy)
  | .closed => Closed.run strict legacy = some (legacy || strict,Closed.ready legacy)

def check : Program → Bool
  | .replace xs => decide (xs = [true,true,true,false,false,true,true,true])
  | .brands xs => decide (xs = [true,false,false,false,false])
  | .pair | .math | .closed => true

theorem check_iff (strict legacy) : check p = true ↔ Matches strict legacy p := by
  cases p with
  | replace xs =>
    rw [check,Matches,replaced]
    constructor
    · intro ok; rw [of_decide_eq_true ok]
    · intro ok; exact decide_eq_true (Prod.mk.inj (Option.some.inj ok)).1.symm
  | brands xs =>
    rw [check,Matches,membership]
    constructor
    · intro ok; rw [of_decide_eq_true ok]
    · intro ok; exact decide_eq_true (Prod.mk.inj (Option.some.inj ok)).1.symm
  | pair => exact ⟨fun _ => (matching strict legacy).1,fun _ => rfl⟩
  | math => exact ⟨fun _ => (rejects_math strict legacy).2.2,fun _ => rfl⟩
  | closed => exact ⟨fun _ => (Closed.preserved strict legacy).1,fun _ => rfl⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
    ∀ legacy, Matches strict legacy p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,
    fun legacy => (check_iff strict legacy).mp ran⟩

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,seen,read,ran⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr read,(check_iff strict false).mpr (ran false)⟩

end JsProof.Test262.ReferenceLineage
