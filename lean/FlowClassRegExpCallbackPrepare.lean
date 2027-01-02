import FlowClassRegExpCallbackBody

/-! Keep installation of a function before a literal distinct from its
    allocation after a custom exec closure and its captured result. The
    object identities and both intermediate heaps are part of preparation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine)
open Flow.PatternProtocol (Methods Models)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess (Dispatches)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpProtocol.ProtocolFlow (observe observe_iff matcher matcher_models)
open RegExpMatch.AccessFlow (path_effect resolves)
open RegExpResult.ResultFlow (Build heap boot setupPlan create_iff)
open RegExpCursor.CursorFlow (literalFields record_effect)

def builtin (p : RegExpSyntax.Literal) (fn : ObjectId) (c : RegExpCursor.Context) : Installation :=
  let src := some (RegExpProtocol.Instance.mk c p.flags)
  ⟨⟨RegExpMatches.ops src [],fn,c.id⟩,matcher src [],matcher_models src [],fires⟩

def custom (src : RegExpResult.Context) (fn : ObjectId) : Installation :=
  ⟨⟨RegExpResult.ops src,fn,src.rx⟩,RegExpResult.ResultFlow.engine src,
    RegExpResult.ResultFlow.models src,fires⟩

def function : Code ObjectId := StringScripts.StringFlow.allocate (proto RegExpIterator.functionPrototype)

def preparePlan : Site → Build Installation
  | .inline p => (heap.embed function).bind fun fn =>
    (heap.embed (RegExpArray.ArrayFlow.create p)).bind fun c =>
      .done (builtin p fn c)
  | .overrideExec p fs => (setupPlan p fs).bind fun src =>
    (heap.embed function).bind fun fn => .done (custom src fn)

theorem allocated {h i t} :
    Runs machine function h i t ↔ allocate h = (i,t) ∧ h.node i = none := by
  rw [Flow.Linear.runs_iff]
  change some (allocate h) = some (i,t) ↔ _
  rw [Option.some.injEq]
  refine ⟨fun e => ⟨e,?_⟩,And.left⟩
  have fresh : h.node (allocate h).1 = none := h.allocate_fresh _
  rw [e] at fresh
  exact fresh

theorem prepared_iff {site c h} :
    (∃ z u, Runs machine (preparePlan site) boot z u ∧ z.ctx = c ∧ u.heap = h) ↔
      Prepared site c h := by
  constructor
  · rintro ⟨z,u,ran,rfl,rfl⟩
    cases site with
    | inline p =>
      obtain ⟨_,y,fn,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,_,rx,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨_,reserved,rfl⟩ := heap.frame.mp fn
      obtain ⟨_,made,rfl⟩ := heap.frame.mp rx
      obtain ⟨fresh,free⟩ := allocated.mp reserved
      exact .inline p _ fresh free (create_iff.mp made)
    | overrideExec p fs =>
      obtain ⟨src,y,rx,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,_,fn,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨_,reserved,rfl⟩ := heap.frame.mp fn
      obtain ⟨fresh,free⟩ := allocated.mp reserved
      exact .custom src (RegExpResult.ResultFlow.prepared.mp ⟨y,rx,rfl⟩) fresh free
  intro ready
  cases ready with
  | inline p c fresh free made =>
    exact ⟨_,_,.bind (heap.frame.mpr ⟨_,allocated.mpr ⟨fresh,free⟩,rfl⟩)
      (.bind (heap.frame.mpr ⟨_,create_iff.mpr made,rfl⟩) .done),rfl,rfl⟩
  | custom src ready fresh free =>
    obtain ⟨y,rx,rfl⟩ := RegExpResult.ResultFlow.prepared.mpr ready
    exact ⟨_,_,.bind rx (.bind (heap.frame.mpr ⟨_,allocated.mpr ⟨fresh,free⟩,rfl⟩) .done),rfl,rfl⟩

end JsProof.Test262.RegExpCallback.CallbackFlow
