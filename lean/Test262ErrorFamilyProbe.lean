import Test262ErrorFamilyEval
import Test262GeneratorMetaObserve

/-!
Reuse the pinned property helper, including its final destructive delete.
The value field may select a constructor by identity, so the separate
comparison uses the pre-probe realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def World.probeHeap (h : World) : GeneratorMeta.World :=
  {helpers := h.helpers,heap := h.heap}

def Expect.probe (q : Expect) : GeneratorMeta.Probe :=
  .descriptor none q.writable q.enumerable q.configurable

def Expect.valueOK (h : World) (d : Descriptor) (q : Expect) : Option Unit := do
  match q.expected with
  | none => return ()
  | some e =>
    let .data v _ _ _ := d | none
    let (expected,_) ← e.eval h
    guard (Properties.same v expected)

def World.verify (h : World) (obj : Term) (k : Text) (q : Expect) :
    Option (ObjectId × Descriptor × World) := do
  let (.object i,t) ← obj.eval h | none
  let (d,u) ← q.probe.run t.probeHeap i (.string k)
  q.valueOK t d
  return (i,d,{ t with heap := u.heap })

theorem valueOK {h q d} (ok : Expect.valueOK h d q = some ()) :
    ∀ e, q.expected = some e →
      ∃ v w c b s, d = .data v w b c ∧ e.eval h = some (v,s) := by
  intro e expected
  rw [Expect.valueOK,expected] at ok
  cases d with
  | accessor => cases ok
  | data v w b c =>
    obtain ⟨⟨x,t⟩,seen,ok⟩ := unpack ok
    have eq := (Properties.same_iff v x).mp (guarded ok)
    cases eq
    exact ⟨v,w,c,b,t,rfl,seen⟩

theorem verified {h v k q i d t} (ok : World.verify h v k q = some (i,d,t)) :
    ∃ a b, v.eval h = some (.object i,a) ∧
      GeneratorMeta.Probed a.probeHeap i (.string k) q.probe d b ∧
      (∀ e, q.expected = some e →
        ∃ x w c enumerable s, d = .data x w enumerable c ∧ e.eval a = some (x,s)) ∧
      t = { a with heap := b.heap } := by
  rw [World.verify] at ok
  obtain ⟨⟨r,a⟩,seen,ok⟩ := unpack ok
  cases r with
  | primitive | symbol => cases ok
  | object j =>
    obtain ⟨⟨desc,b⟩,check,ok⟩ := unpack ok
    obtain ⟨u,matchValue,ok⟩ := unpack ok
    cases u
    cases ok
    exact ⟨a,b,seen,GeneratorMeta.probed check,valueOK matchValue,rfl⟩
end JsProof.Test262.ErrorFamily
