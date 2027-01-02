import FlowErrorFamilyTerm
import FlowGeneratorMetaProbe
import FlowLinearIsolate

/-!
Run the property helper in a private view of the realm. Its destructive
operations are published only after comparing the expected term against
the original identity in the pre-probe realm. Effects of evaluating that
term do not replace the helper's resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

def agrees (d : Descriptor) (q : Expect) : Code World Unit := .read fun h =>
  match q.expected with
  | none => .done ()
  | some e =>
    match d with
    | .data actual _ _ _ =>
      (isolate h (term e)).bind fun expr => insist (Properties.same actual expr.1) (.done ())
    | _ => .blocked "expected a value-bearing descriptor"

theorem agrees_eq (d : Descriptor) (q : Expect) (h : World) :
    effect (agrees d q) h = (q.valueOK h d).map (fun a => (a,h)) := by
  rw [agrees,effect,Expect.valueOK]
  cases q.expected with
  | none => rfl
  | some e =>
    cases d with
    | accessor => rfl
    | data actual _ _ _ =>
      dsimp only
      rw [sequence,isolate_eq,term_eq]
      rcases e.eval h with _|⟨expected,_⟩
      · rfl
      · dsimp only [Option.map,Bind.bind,Option.bind]
        cases Properties.same actual expected <;> rfl

def verify (obj : Term) (k : Text) (q : Expect) : Code World (ObjectId × Descriptor) :=
  (term obj).bind fun
    | .object j => .read fun h =>
      (isolate h.probeHeap (GeneratorMetaComposition.probe j (.string k) q.probe)).bind fun result =>
        (agrees result.1 q).bind fun _ =>
          .write {h with heap := result.2.heap} (.done (j,result.1))
    | _ => .blocked "property helper requires an object"

theorem verify_eq (obj : Term) (k : Text) (q : Expect) (h : World) :
    effect (verify obj k q) h =
      (h.verify obj k q).map fun (j,d,u) => ((j,d),u) := by
  rw [verify,sequence,term_eq,World.verify]
  rcases obj.eval h with _|⟨value,a⟩
  · rfl
  · cases value with
    | object j =>
      dsimp only [Bind.bind,Option.bind,effect]
      rw [sequence,isolate_eq,GeneratorMetaComposition.probe_eq]
      rcases q.probe.run a.probeHeap j (.string k) with _|⟨d,b⟩
      · rfl
      · dsimp only [Option.map,Bind.bind,Option.bind]
        rw [sequence,agrees_eq]
        cases q.valueOK a d <;> rfl
    | _ => rfl

theorem verify_iff {obj : Term} {k : Text} {q : Expect} {d : Descriptor} :
    Trace (verify obj k q) s (i,d) t ↔ s.verify obj k q = some (i,d,t) := by
  rw [Trace,trace_iff,verify_eq]
  constructor
  · rcases s.verify obj k q with _|⟨j,e,u⟩
    · exact fun h => nomatch h
    · intro h; cases h; rfl
  · intro h; rw [h]; rfl

theorem helper_effects {obj : Term} {k : Text} {q : Expect} {d : Descriptor}
    (run : Trace (verify obj k q) s (i,d) t) :
    ∃ a b, Trace (term obj) s (.object i) a ∧
      GeneratorMeta.Probed a.probeHeap i (.string k) q.probe d b ∧
      (∀ e, q.expected = some e →
        ∃ y w c enumerable u, d = .data y w enumerable c ∧ Trace (term e) a y u) ∧
      t = {a with heap := b.heap} := by
  obtain ⟨a,b,found,probe,conditions,rfl⟩ := ErrorFamily.verified (verify_iff.mp run)
  refine ⟨a,b,term_iff.mpr found,probe,?_,rfl⟩
  intro e seen
  obtain ⟨_,_,_,_,_,before,expected⟩ := conditions e seen
  exact ⟨_,_,_,_,_,before,term_iff.mpr expected⟩

end JsProof.Test262.ErrorFamilyComposition
