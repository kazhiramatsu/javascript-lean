import Test262ArgumentIteratorFramesDeep

/-! Create the values cursor only after resolving @@iterator on the actual receiver. A successful read has a fresh iterator-result object in the following world. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

abbrev World := Indexed.World Unit

def beginValues (m : Frame) : Option World := do
  let .true ← original m | none
  return begin (project m) m.id

theorem began {m w} (ok : beginValues m = some w) :
    Original m ∧ w = begin (project m) m.id := by
  unfold beginValues at ok
  obtain ⟨b,h,r⟩ := unpack ok
  cases b with
  | false => cases r
  | true => cases r;exact ⟨original_method h,rfl⟩

def step (q : Actuals) (w : World) (r : Result) : Option World := do
  let (i,t) ← Indexed.next ops w
  let x ← result q t.heap i
  guard (deep x r.expr)
  return t

def FreshPair (out : Indexed.Answer Unit) :=
  ∃ h v b, IteratorResult.Created h ops.proto.object v b out.1 out.2.heap

theorem produced {w out} (s : Indexed.Step ops w out) : FreshPair out := by
  cases s with
  | completed => exact ⟨_,_,_,(Indexed.emitted ops.proto w .undef true).2⟩
  | @exhausted a n t _ _ _ _ =>
    exact ⟨_,_,_,(Indexed.emitted ops.proto (Indexed.stopped t) .undef true).2⟩
  | @emit a n u v t _ _ _ _ _ =>
    exact ⟨_,_,_,(Indexed.emitted ops.proto t v false).2⟩

def Stepped (q : Actuals) (w : World) (r : Result) (t : World) :=
  ∃ i x, Indexed.Step ops w (i,t) ∧ FreshPair (i,t) ∧ Revealed q t.heap i x ∧ Deep x r.expr

theorem stepped {q w r t} (ok : step q w r = some t) : Stepped q w r t := by
  unfold step at ok
  obtain ⟨⟨i,u⟩,a,h⟩ := unpack ok
  obtain ⟨x,b,h⟩ := unpack h
  obtain ⟨_,c,h⟩ := unpack h
  cases h
  exact ⟨i,x,Indexed.step_iff.mp a,produced (Indexed.step_iff.mp a),revealed b,deep_checked (ScopeEval.allowed c)⟩

end JsProof.Test262.ArgumentIteratorFrames
