import FlowClassEscapeRead

/-! Allocate the receiver before the lexical arguments object. A
    successful marker assignment targets the prototype and must leave
    the escaping arguments identity untouched. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def actuals (ns : List Nat) : Code (List V) :=
  Flow.Events.compile (fun n => .done (num n)) ns

theorem values_effect (ns h) :
    effect (actuals ns) h = some (values ns,h) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    unfold actuals at *
    rw [Flow.Events.compile,sequence,effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def createFrame (strict : Bool) (p : ObjectId) (vs : List V) : Code Frame :=
  (emit fun h : Store => h.allocate {prototype := some p}).bind fun self =>
  (ArgumentScripts.MapFlow.visible vs).bind fun o =>
  let f := if strict then ArgumentProbes.poison else ArgumentProbes.fn
  let fields := ArgumentScripts.withMethods strict o f ArgumentProbes.iter
  (emit fun h : Store => h.allocate fields).bind fun localId =>
  .read fun t => .done ⟨self,localId,t⟩

theorem frame_effect (strict p vs h) :
    effect (createFrame strict p vs) h =
      some (create strict h p vs,(create strict h p vs).heap) := by
  rw [createFrame,sequence,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,ArgumentScripts.MapFlow.visible_effect]
  rfl

def mark (m : Frame) (s : Text) : Code Unit :=
  (reference m.self ArgumentProbes.constructorKey).bind fun f =>
  (reference f prototypeKey).bind fun p =>
  insist (decide (p ≠ m.localId)) <|
  .read fun h => requireWrite
    (Flow.OrdinaryAccess.set fire p markerKey (.primitive (.text s)) (.object p) h.nodes.length)

theorem mark_iff {m s t} :
    Runs machine (mark m s) m.heap () t ↔ Published m s t := by
  rw [mark,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨f,h,ctor,rest⟩
    obtain ⟨fn,rfl⟩ := ref_iff.mp ctor
    obtain ⟨p,u,getProto,more⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨whereTo,rfl⟩ := ref_iff.mp getProto
    rw [Flow.Linear.insisting,decide_eq_true_eq,Flow.Runs.read_iff,updated,
      Flow.OrdinaryAccess.set_iff dispatched] at more
    exact ⟨f,p,fn,whereTo,more.1,Objects.set_iff.mpr more.2⟩
  · rintro ⟨f,p,fn,whereTo,different,write⟩
    exact ⟨_,_,ref_iff.mpr ⟨fn,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,ref_iff.mpr ⟨whereTo,rfl⟩,Flow.Linear.insisting.mpr
        ⟨decide_eq_true different,.read (updated.mpr ((Flow.OrdinaryAccess.set_iff
          dispatched ..).mpr (Objects.set_iff.mp write)))⟩⟩⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow
