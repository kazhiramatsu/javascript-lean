import Test262BufferMetaRealm
import ObjectRules

/-!
Pinned verifyProperty path and its heap effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMeta
open JsProof.Values JsProof.Objects
open GeneratorMeta

structure Expected where
  expected : Option Text
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Expected.probe (q : Expected) : Probe :=
  .descriptor (q.expected.map Datum.text) q.writable q.enumerable q.configurable

/-- The descriptor value check is accompanied by an actual ordinary property read.
The helper is enabled only for the two properties profiles. Both built-ins are
non-writable, non-enumerable and configurable. -/
def inspect (h : World) (i : ObjectId) (q : Expected) : Option World := do
  let (.normal v,a) ← Objects.get invoke h.heap i (key "name") (.object i) 1 | none
  let (.data old false false true,t) ←
    q.probe.run {h with heap := a} i (key "name") | none
  guard (Properties.same v old)
  return t

structure Inspected (h : World) (i : ObjectId) (q : Expected) (t : World) : Prop where
  linked : ∃ old v a,
    Get invoke h.heap i (key "name") (.object i) 1 (.normal v,a) ∧
    q.probe.run {h with heap := a} i (key "name") =
      some (.data old false false true,t) ∧ Properties.same v old = true

theorem inspect_iff : inspect h i q = some t ↔ Inspected h i q t := by
  constructor
  · intro ok
    rw [inspect] at ok
    obtain ⟨⟨r,a⟩,read,ok⟩ := unpack ok
    cases r with
    | typeError | throwValue => cases ok
    | normal v =>
      obtain ⟨⟨d,u⟩,checked,ok⟩ := unpack ok
      cases d with
      | accessor => cases ok
      | data old w e c =>
        cases w <;> cases e <;> cases c <;> try cases ok
        obtain ⟨_,same,ok⟩ := unpack ok
        cases ok
        exact ⟨old,v,a,get_iff.mpr read,checked,guarded same⟩
  · rintro ⟨old,v,a,read,checked,same⟩
    rw [inspect]
    apply repack (get_iff.mp read)
    apply repack checked
    change (guard (Properties.same v old) >>= fun _ => some t) = _
    rw [same]
    rfl

theorem Inspected.effects (p : Inspected h i q t) :
    ∃ o value ready b final,
      h.heap.node i = some o ∧
      o.own (key "name") = some (.data value false false true) ∧
      ¬ Properties.Enumerates h.heap i (key "name") ∧
      q.probe.agrees value false true = true ∧
      writeCheck h.heap i (key "name") value false = some ready ∧
      Properties.delete ready i (key "name") = some (.normal b,t.heap) ∧
      t.heap.node i = some final ∧ (final.own (key "name")).isNone = true := by
  obtain ⟨old,v,a,read,checked,_⟩ := p.linked
  rw [Probe.run] at checked
  obtain ⟨_,_,checked⟩ := unpack checked
  generalize rh : ({h with heap := a}).role i = role at checked
  have fromNode :
      ∃ o ready, a.node i = some o ∧
        o.own (key "name") = some (.data old false false true) ∧
        q.probe.agrees old false true = true ∧
        writeCheck a i (key "name") old false = some ready ∧
        deleteCheck ready i (key "name") true = some t.heap := by
    have tail :
        (do
          let o ← a.node i
          let .data old w false c ← o.own (key "name") | none
          guard (q.probe.agrees old w c)
          let ready ← writeCheck a i (key "name") old w
          let final ← deleteCheck ready i (key "name") c
          return (.data old w false c,{h with heap := final})) =
        some (Descriptor.data old false false true,t) := by
      cases role <;> first | exact checked | cases checked
    obtain ⟨o,node,tail⟩ := unpack tail
    obtain ⟨d,own,tail⟩ := unpack tail
    cases d with
    | accessor => cases tail
    | data x w e c =>
      cases e with
      | true => cases tail
      | false =>
        obtain ⟨_,agree,tail⟩ := unpack tail
        obtain ⟨ready,wrote,tail⟩ := unpack tail
        obtain ⟨final,deleted,tail⟩ := unpack tail
        cases tail
        exact ⟨o,ready,node,own,guarded agree,wrote,deleted⟩
  obtain ⟨o,ready,node,own,agree,wrote,deleted⟩ := fromNode
  have eq : a = h.heap := by
    have rr := get_iff.mp read
    rw [Objects.get] at rr
    cases s : search h.heap i (key "name") 1 with
    | none => rw [s] at rr; cases rr
    | some hit =>
      rw [s] at rr
      have memory (d : Option Descriptor) :
          (readDescriptor invoke h.heap (.object i) d).2 = h.heap := by
        cases d with
        | none => rfl
        | some d =>
          cases d with
          | data => rfl
          | accessor f =>
            cases f with
            | none => rfl
            | some f =>
              change (invoke f _ [] h.heap).2 = _
              unfold invoke
              split <;> rfl
      exact (congrArg Prod.snd (Option.some.inj rr)).symm.trans (memory _)
  subst a
  obtain ⟨b,final,deletion,lost,absent⟩ := deleteChecked deleted
  exact ⟨o,old,ready,b,final,node,own,hidden_own node own,agree,wrote,deletion,lost,absent⟩

end JsProof.Test262.BufferMeta
