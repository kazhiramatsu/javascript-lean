import Test262AsyncSpreadContract

/-!
The yield sequence is reached independently of successful assertions. This law covers arbitrary dense array contents, every pair of data keys and all generator declaration forms. Only the observer remains queued.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def advanceJobs (d : Driver) (s : World) : Nat → Option World
  | 0 => some s
  | n+1 => do advanceJobs d (← d.engine.step s) n

def Scene.beforeCheck : Scene → Nat
  | .single .. => 2
  | .multiple .. => 5
  | .record .. => 4

def Scene.checkDest : Scene → Nat
  | .single .. => 3
  | .multiple .. => 8
  | .record .. => 5

def Program.boundary (p : Program) : Option World := do
  advanceJobs p.driver (← p.driver.launch) p.scene.beforeCheck

def snapshot (w : World) := (w.data.replied, w.data.pending, w.data.tested, w.data.signals,
  w.tasks.queue.map Prod.fst)

def predicted (dest : Nat) (replies : List Reply) :=
  (replies,([] : List Request),(none : Option Bool),([] : List Async.Value),[Tag.check dest])

theorem prepare (form : AsyncDelegate.Form) (scene : Scene) (tests : List Test) :
    launch ⟨form,scene,tests,1⟩ = enter scene := by
  rw [launch]
  dsimp only
  rw [AsyncDelegate.selected]
  change (do
    guard (form.selection = form.selection)
    let (d,ops) ← enter scene
    guard (d.calls == 1)
    return (d,ops)) = enter scene
  rw [AsyncEdge.allowed (Eq.refl form.selection)]
  cases scene <;> rfl

theorem produced (form : AsyncDelegate.Form) (scene : Scene) (tests : List Test) :
    (Program.mk form scene tests 1).boundary.map snapshot =
      some (predicted scene.checkDest scene.replies) := by
  let d := (Program.mk form scene tests 1).driver
  change ((do advanceJobs d (← AsyncEdge.send {} (launch ⟨form,scene,tests,1⟩)) scene.beforeCheck) : Option World).map snapshot = _
  rw [prepare]
  cases scene with
  | single xs =>
    change some (predicted 3 [⟨0,undef,false⟩,⟨2,literalArray 1 (collect [] xs),false⟩]) = _
    rw [array_contents,List.nil_append]
    rfl
  | multiple xs ys =>
    change some (predicted 8 [⟨0,undef,false⟩,⟨2,literalArray 2 ys,false⟩,
      ⟨6,literalArray 1 (collect [] ys),false⟩]) = _
    rw [array_contents,List.nil_append]
    rfl
  | record f a b c =>
    rcases a with ⟨_|_,v⟩ <;> rcases c with ⟨_|_,w⟩ <;> rfl

theorem reached (form : AsyncDelegate.Form) (scene : Scene) (tests : List Test) :
    ∃ w, (Program.mk form scene tests 1).boundary = some w ∧
      w.data.replied = scene.replies ∧ w.data.pending = [] ∧ w.data.tested = none ∧
      w.data.signals = [] ∧ w.tasks.queue.map Prod.fst = [.check scene.checkDest] := by
  have outcome := produced form scene tests
  cases here : (Program.mk form scene tests 1).boundary with
  | none => rw [here] at outcome; cases outcome
  | some w =>
    rw [here] at outcome
    obtain ⟨replied,e⟩ := Prod.mk.inj (Option.some.inj outcome)
    obtain ⟨pending,e⟩ := Prod.mk.inj e
    obtain ⟨tested,e⟩ := Prod.mk.inj e
    obtain ⟨signals,next⟩ := Prod.mk.inj e
    exact ⟨w,rfl,replied,pending,tested,signals,next⟩

end JsProof.Test262.AsyncSpread
