import Test262JumpEvalRealm

/-!
A complete direct-eval call in a post-tested labelled loop. Both the second increment and the sentinel error are real instructions. The throw bypasses them, the loop test and any update. The protected statement observes the actual SyntaxError instance in its own realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpEval
open GeneratorMeta (V flag truth)
open Values (Text)
abbrev Action := TryFlow.Action State V

def advance (x : Bool) : Action := fun s =>
  if x then
    if s.x+1 ≤ 2^53 then some (.normal (some (GeneratorMeta.num s.x)),{s with x := s.x+1})
    else none
  else
    if s.y+1 ≤ 2^53 then some (.normal (some (GeneratorMeta.num s.y)),{s with y := s.y+1})
    else none

def failure : Action := fun s =>
  let (id,h) := s.world.fresh .plain {}
  some (.thrown (.object id),{s with world := h,failed := s.failed+1})

def sequence (a b : Action) : Action := fun s => do
  let (r,t) ← a s
  match r with
  | .normal none => b t
  | .normal (some v) => pure (TryFlow.restore v (← b t))
  | _ => pure (r,t)

def body (code : Text) : Action := sequence (advance true)
  (sequence (perform enclosing code) (advance false))

def loop (code : Text) (labels : List String) : TryLoop.Loop State V :=
  ⟨fun _ => some false,TryLoop.adapt labels (body code),some⟩

def block (code : Text) : Action :=
  sequence (TryFlow.withLabel "LABEL1"
    (fun labels => (loop code labels).run 1 false .undef) []) failure

def instanceTest (v : V) : TryFlow.Test State V := fun s => do
  let ok ← s.world.instanceTest v 0
  pure (.ok (flag (!ok)),s)

def handler : TryFlow.Handler State V := fun v s =>
  TryFlow.condition .undef truth (instanceTest v) failure TryFlow.empty
    {s with caught := v::s.caught}

def evaluate (code : Text) : Action := TryFlow.run .undef (block code) (some handler) none

def afterX (s : State) := {s with x := s.x+1}
def exception (s : State) := Objects.Value.object (allocateError s.world).1
def post (s : State) (code : Text) :=
  {entering code (afterX s) with caught := exception s::s.caught}

variable {code : Text} {j : Jump}

theorem raised (parsed : decode code = some j) (s : State) (small : s.x+1 ≤ 2^53) :
    body code s = some (.thrown (exception s),entering code (afterX s)) := by
  unfold body sequence
  have hit := abort parsed enclosing (afterX s)
  have entered : advance true s = some (.normal (some (GeneratorMeta.num s.x)),afterX s) := by
    dsimp only [advance,ite_true]
    rw [ite_eq_left small]
    rfl
  exact GeneratorMeta.repack entered (GeneratorMeta.repack (GeneratorMeta.repack hit rfl) rfl)

theorem through_loop (parsed : decode code = some j) (s : State) (small : s.x+1 ≤ 2^53) :
    TryLoop.Trace (loop code ["LABEL1"]) 1 false .undef s
      (.thrown (exception s),entering code (afterX s)) :=
  .done (TryLoop.throw_skips rfl (TryLoop.routed (raised parsed s small)))

theorem skips_sentinel (parsed : decode code = some j) (s : State) (small : s.x+1 ≤ 2^53) :
    block code s = some (.thrown (exception s),entering code (afterX s)) := by
  have ran := TryLoop.run_iff.mpr ⟨1,Nat.le_refl _,through_loop parsed s small⟩
  have labelled : TryFlow.withLabel "LABEL1"
      (fun labels => (loop code labels).run 1 false .undef) [] s =
      some (.thrown (exception s),entering code (afterX s)) :=
    TryFlow.labelled_iff.mpr ⟨_,ran,.thrown⟩
  exact GeneratorMeta.repack labelled rfl

theorem execution (parsed : decode code = some j) :
    TryFlow.Execution .undef (block code) (some handler) none {}
      (.normal (some .undef),post {} code) := by
  have caught : handler (exception {}) (entering code (afterX {})) =
      some (.normal (some .undef),post {} code) :=
    TryFlow.no_else (x := flag false) rfl rfl
  exact TryFlow.caught (e := .normal (some .undef)) (skips_sentinel parsed {} (by decide)) caught

end JsProof.Test262.JumpEval
