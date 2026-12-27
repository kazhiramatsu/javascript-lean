import Test262AsyncSpreadNotice

/-!
There are two independent FIFOs. Each warm reaction settles the current request. Synchronous resumption of another pending request can schedule an await job. A completed handoff enters the next request before the catch reaction is enqueued.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
def record (p : Program) (fresh : Nat) (d : Data) (j : Job) : Transition := do
  let (after,ops) ← dispatch p fresh d j
  return ({after with path := d.path ++ [j.1]},ops)

def Scene.order : Scene → List Tag
  | .single .. => [.warm 0,.warm 2,.check 3,.done 4]
  | .multiple .. => [.warm 0,.warm 2,.handoff 3,.warm 6,.recover 4,.check 8,.done 9]
  | .record .. => [.warm 0,.warm 2,.warm 3,.warm 4,.check 5,.done 6]

def Scene.replies : Scene → List Reply
  | .single xs => [⟨0,undef,false⟩,⟨2,literalArray 1 xs,false⟩]
  | .multiple _ ys =>
    [⟨0,undef,false⟩,⟨2,literalArray 2 ys,false⟩,⟨6,literalArray 1 ys,false⟩]
  | .record f a b c =>
    [⟨0,undef,false⟩,⟨2,undef,false⟩,⟨3,literalObject 3 b,false⟩,
      ⟨4,.reference 1 (.record (((one a).put f).put c)),false⟩]

def finished : Frame → Bool
  | .yielded => true
  | _ => false

def Scene.accept (scene : Scene) (d : Data) : Bool :=
  decide (d.pending = [] ∧ d.calls = 1 ∧ finished d.pause.frame = true ∧
    d.path = scene.order ∧ d.replied = scene.replies ∧
    d.tested = some true ∧ d.signals = [Async.undef])

def Program.driver (p : Program) : Driver := ⟨launch p,record p,p.scene.accept⟩

def Program.compareHelper (p : Program) := p.scene.bridge

def Program.check (p : Program) (helper : Bool) :=
  (p.compareHelper == helper) && p.driver.check p.scene.order.length

def Program.Passes (p : Program) (helper : Bool) : Prop :=
  p.compareHelper = helper ∧ p.driver.Passes

end JsProof.Test262.AsyncSpread
