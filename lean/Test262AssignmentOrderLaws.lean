import Test262AssignmentOrderEvaluate

/-!
Expose the key conversion and Set phases as separate steps. The
conversion reads its argument on the heap after the RHS. A text result
from the first ordinary method skips valueOf.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

variable {strict : Bool} {p : Program} {h z : World} {input : Input}

theorem Ordered.key_after_read (done : Ordered strict p input h z) :
    ∃ b t raw u v w obj s k r out,
      base p.kind h = some (.normal b,t) ∧ index p.kind t = some (.normal raw,u) ∧
      input.Read u v w ∧ Lineage.coerce ObjectBox.realm w b = some (.normal obj,s) ∧
      Objects.Compound.Property.key (hooks p) s raw = some (.normal k,r) ∧
      Set (hooks p).calls r obj k v b r.nodes.length out ∧
      Objects.Compound.setResult strict out = (.normal (),z) := by
  obtain ⟨_,_,_,_,_,_,lhs,arg,read,write⟩ := done
  cases write with
  | normal box converted =>
    cases converted with
    | normal typed result =>
      obtain ⟨_,set_,done⟩ := result
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,lhs,arg,read,box,typed,set_,done⟩

theorem toString_only {name : String} {label result : Text} {id fn : ObjectId}
    (absent : ObjectBox.read h id (.symbol 11) = some .undef)
    (method : ObjectBox.read h id Conversion.toStringKey = some (.object fn))
    (callable : ObjectBox.callable h fn = true)
    (call : dispatch name ".toString" label 0 h (.object fn) (.object id) [] =
      some (.normal (.primitive (.text result)),z)) :
    convert name label h (.object id) = some (.normal (.string result),z) ∧
    Pushed h label z := by
  have missing : (converter name label).get h id (.symbol 11) = some (.normal .undef,h) :=
    repack absent rfl
  have got : (converter name label).get h id Conversion.Hint.string.first =
      some (.normal (.object fn),h) := repack method rfl
  have path : Conversion.Exotic.FromObject (converter name label) 11 h id (some .string)
      (.normal (.primitive (.text result)),z) :=
    .fallback missing rfl (.immediate (.called got callable call))
  refine ⟨?_,(dispatch_iff.mp call).2.2.2.2⟩
  unfold convert CompoundAccess.toKey
  rw [Conversion.Exotic.run,path.exec]
  rfl

theorem write_invokes_setter {targetId setter : ObjectId} {o : Object} {v : V}
    (node : h.node targetId = some o)
    (slot : o.own (key "q") = some (.accessor none (some setter) true true))
    (read : calls "target" ".set" p.setter 1 setter (.object targetId) [v] h =
      (.normal .undef,z)) :
    Set (hooks p).calls h targetId (key "q") v (.object targetId) 1 (.normal true,z) ∧
    Pushed h p.setter z := by
  have done : Set (hooks p).calls h targetId (key "q") v (.object targetId) 1
      (Outcome.map (fun _ => true)
        (calls "target" ".set" p.setter 1 setter (.object targetId) [v] h)) :=
    ⟨_,.own node slot,.setter⟩
  rw [read] at done
  exact ⟨done,(call_logged read).2.2.2.2⟩
end JsProof.Test262.AssignmentOrder
