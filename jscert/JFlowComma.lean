import FlowSpecs
import FlowBinaryExpr

/-!
A comparison rule for expressions with effects. The module and the
Test262 machine have distinct state types. A view records the shared
observations. Every finite result must match in both directions,
including the resulting state as seen by that view.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.FlowBridge.Comma
open JsProof.Flow JsProof.Test262
abbrev View := World → BinaryScript.World
abbrev Computation := BinaryScript.World → BinaryScript.Step
abbrev Result := Except BinaryScript.Fault Val

def fault : BinaryScript.Fault → Abrupt
  | .typeError => .typeError
  | .rangeError => .rangeError
  | .referenceError => .referenceError
  | .thrown v => .throwValue v

def reply : Result → Reply
  | .ok v => .ok v
  | .error e => .error (fault e)

/-- A source completion with no Test262 counterpart invalidates the
correspondence. No default failure or default heap is used. -/
def Same (sys : Machine) (view : View) (p : Action Val) (f : Computation) : Prop :=
  ∀ s r h, (∃ t, Runs sys p s r t ∧ view t = h) ↔
    ∃ c, f (view s) = some (c,h) ∧ reply c = r

variable {sys : Machine} {view : View} {p : Action Val} {f : Computation}
  {k : Val → Action Val} {g : Val → Computation}

theorem pure (x : Val) : Same sys view (Act.pure x) (fun h => BinaryScript.done h x) := by
  intro s r h
  constructor
  · rintro ⟨_,ran,rfl⟩
    cases ran
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,eq,rfl⟩
    cases eq
    exact ⟨_,.done,rfl⟩

/-- The continuation needs a correspondence only at returned values.
The witness includes the projected state that supplied the value. -/
theorem forward_on_results (first : Same sys view p f)
    (rest : ∀ x, (∃ s h, f (view s) = some (.ok x,h)) → Same sys view (k x) (g x)) :
    Same sys view (Act.bind p k) (fun h => BinaryScript.forward (f h) g) := by
  intro s r h
  dsimp only
  constructor
  · rintro ⟨t,ran,rfl⟩
    obtain ⟨a,u,left,right⟩ := Runs.bind_iff.mp ran
    obtain ⟨c,eq,rfl⟩ := (first s a (view u)).mp ⟨u,left,rfl⟩
    rw [eq]
    cases c with
    | error e => cases right; exact ⟨_,rfl,rfl⟩
    | ok x => exact (rest x ⟨_,_,eq⟩ u r (view t)).mp ⟨_,right,rfl⟩
  · rintro ⟨c,done,rfl⟩
    cases hit : f (view s) with
    | none => rw [hit] at done; cases done
    | some pair =>
      obtain ⟨a,u⟩ := pair
      obtain ⟨w,left,rfl⟩ := (first s (reply a) u).mpr ⟨a,hit,rfl⟩
      rw [hit] at done
      cases a with
      | error e =>
        cases done
        exact ⟨_,.aborted left,rfl⟩
      | ok x =>
        obtain ⟨t,right,same⟩ := (rest x ⟨_,_,hit⟩ w (reply c) h).mpr ⟨c,done,rfl⟩
        exact ⟨_,left.thenDo right,same⟩

theorem forward (first : Same sys view p f) (rest : ∀ x, Same sys view (k x) (g x)) :
    Same sys view (Act.bind p k) (fun h => BinaryScript.forward (f h) g) :=
  forward_on_results first (fun x _ => rest x)

def Matches (sys : Machine) (view : View) (m : Module) (a : Flow.Expr)
    (x : BinaryScript.Expr) := Same sys view (eval m a) (BinaryScript.evaluate true x)

variable {m : Module} {a b : Flow.Expr} {x y : BinaryScript.Expr}

theorem literal (v : Val) : Matches sys view m (.lit v) (.literal v) := by
  intro s r h
  rw [BinaryScript.evaluate]
  constructor
  · rintro ⟨_,ran,rfl⟩
    cases ran
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,eq,rfl⟩
    cases eq
    exact ⟨_,.done,rfl⟩

theorem grouped (sub : Matches sys view m a x) : Matches sys view m a (.group x) := by
  intro s r h
  rw [BinaryScript.evaluate]
  exact sub s r h

theorem comma (left : Matches sys view m a x) (right : Matches sys view m b y) :
    Matches sys view m (.comma a b) (.binary .sequence x y) := by
  have chain := forward (k := fun _ => eval m b) (g := fun _ => BinaryScript.evaluate true y)
    left (fun _ => right)
  intro s r h
  have bind (t : World) : Runs sys (eval m (.comma a b)) s r t ↔
      Runs sys (Act.bind (eval m a) (fun _ => eval m b)) s r t := by
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  refine (exists_congr (fun t => and_congr (bind t) Iff.rfl)).trans ?_
  rw [chain, BinaryScript.evaluate,BinaryScript.binary]
  dsimp only
  cases BinaryScript.evaluate true x (view s) with
  | none => rfl
  | some pair =>
    obtain ⟨tag,w⟩ := pair
    cases tag with
    | error e => rfl
    | ok v =>
      change (∃ c, BinaryScript.evaluate true y w = some (c,h) ∧ reply c = r) ↔
        ∃ c, BinaryScript.forward (BinaryScript.evaluate true y w)
          (fun b u => BinaryScript.done u b) = some (c,h) ∧ reply c = r
      cases BinaryScript.evaluate true y w with
      | none => rfl
      | some p => obtain ⟨_ | _,_⟩ := p <;> rfl

theorem truth (x : Val) : Flow.truth x = ObjectBox.truth x := by
  cases x <;> rfl

theorem logical (isAnd : Bool) (left : Matches sys view m a x) (right : Matches sys view m b y) :
    Matches sys view m (.binary (if isAnd then .andOp else .orOp) a b)
      (.binary (if isAnd then .and else .or) x y) := by
  let op : Binary := if isAnd then .andOp else .orOp
  let part : Val → Computation := fun v =>
    if isAnd then
      (fun h => if ObjectBox.truth v then BinaryScript.evaluate true y h else BinaryScript.done h v)
    else
      (fun h => if ObjectBox.truth v then BinaryScript.done h v else BinaryScript.evaluate true y h)
  have step (v : Val) : Same sys view (combine m op v (eval m b)) (part v) := by
    unfold op part
    cases isAnd
    · change Same sys view (match some (!Flow.truth v) with
        | some false => Act.pure v
        | some true => eval m b
        | none => Act.bind (eval m b) (SourceConversion.binaryOp m .orOp v))
          (fun h => if ObjectBox.truth v then BinaryScript.done h v else BinaryScript.evaluate true y h)
      rw [truth]
      cases ObjectBox.truth v <;> first | exact right | exact pure _
    · change Same sys view (match some (Flow.truth v) with
        | some false => Act.pure v
        | some true => eval m b
        | none => Act.bind (eval m b) (SourceConversion.binaryOp m .andOp v))
          (fun h => if ObjectBox.truth v then BinaryScript.evaluate true y h else BinaryScript.done h v)
      rw [truth]
      cases ObjectBox.truth v <;> first | exact right | exact pure _
  have flow := forward left step
  intro s r h
  have bind (t : World) : Runs sys (eval m (.binary op a b)) s r t ↔
      Runs sys (Act.bind (eval m a) (fun v => combine m op v (eval m b))) s r t := by
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  refine (exists_congr (fun t => and_congr (bind t) Iff.rfl)).trans ?_
  rw [flow, BinaryScript.evaluate]
  dsimp only [part]
  cases isAnd <;> rfl

/-- The same final answer is witnessed by the explicit Test262 machine. -/
theorem trace (sub : Matches sys view m a x) (s : World) (r : Reply)
    (h : BinaryScript.World) :
    (∃ t, Runs sys (eval m a) s r t ∧ view t = h) ↔
    ∃ c, VM.Trace BinaryComposition.expansion
      (VM.start (BinaryComposition.expr true x) (view s)) (VM.start (.done c) h) ∧ reply c = r := by
  rw [sub s r h]
  exact exists_congr fun _ => and_congr BinaryComposition.expr_trace.symm Iff.rfl

end JsProof.JSCert.FlowBridge.Comma
