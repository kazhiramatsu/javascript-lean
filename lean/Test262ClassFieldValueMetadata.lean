import Test262ClassFieldValueObserve

/-!
A successful anonymous field initialization first allocates a
function distinct from the live receiver and then places its identity
in either a private slot or an ordinary public descriptor. Its closure,
name and length remain observable after the write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

def Held (u : State) (hidden : Bool) (i owner : ObjectId) (name : String) (v : V) :=
  if hidden then u.slot ⟨i,owner,name⟩ = some v
  else ∃ o, u.heap.node i = some o ∧ o.own (key name) = some (.fresh v)

variable {s t u : State} {i fn : ObjectId} {o : Object} {label : String}
  {stat hidden : Bool} {f : Function}

theorem Written.preserve_other (ok : Written t hidden i label (.object fn) u) (ne : fn ≠ i) :
    Held u hidden i t.cls.ctor label (.object fn) ∧
    u.heap.node fn = t.heap.node fn ∧ u.closure fn = t.closure fn := by
  cases hidden with
  | false =>
    have publicField : Public t i label (.fresh (.object fn)) u := ok
    obtain ⟨_,step,rfl⟩ := publicField
    exact ⟨step.effect.1,step.effect.2.2 fn ne,rfl⟩
  | true =>
    have held := (Written.private_slot ok).2
    obtain ⟨_,rfl⟩ := ok
    exact ⟨held,rfl,rfl⟩

theorem anonymous_field (live : s.heap.node i = some o)
    (fresh : Evaluated s stat hidden i label (.function f) (.object fn) t)
    (written : Written t hidden i label (.object fn) u) :
    fn ≠ i ∧ Held u hidden i s.cls.ctor label (.object fn) ∧
      u.closure fn = some (capture s stat i f) ∧
      ∃ obj, u.heap.node fn = some obj ∧
        obj.own (key "name") = some
          (.data (.primitive (.text (display hidden label))) false false true) ∧
        obj.own (key "length") = some
          (.data (.primitive (.number (.ofNat f.params.length))) false false true) := by
  have eq : spawn s stat hidden i label f = (.object fn,t) := fresh
  have result := allocated s stat hidden i label f
  rw [eq] at result
  obtain ⟨_,same,absent,node,closure,_⟩ := result
  cases same
  have ne : fn ≠ i := by
    intro same
    rw [same,live] at absent
    cases absent
  obtain ⟨held,unchanged,closed⟩ := written.preserve_other ne
  have owner : t.cls = s.cls := by cases eq;rfl
  rw [owner] at held
  exact ⟨ne,held,closed.trans closure,_,unchanged.trans node,metadata f hidden label⟩
end JsProof.Test262.ClassFieldValue
