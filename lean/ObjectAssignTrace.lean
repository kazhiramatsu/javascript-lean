import ObjectAssignPlan

/-! Trace composition and replay. An event denotes one actual request
with its own post-state. A failing request must be the last one. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
variable {S A B C X : Type}

inductive Replay (ops : Ops S) : Heap S → List Event → Heap S → Prop where
  | done : Replay ops h [] h
  | normal {D : Type} {r : Request D} {x : D} :
      r.invoke ops h = some (.normal x,h') → Replay ops h' es after →
      Replay ops h (r.record (.normal x) :: es) after
  | failed {D : Type} {r : Request D} : r.invoke ops h = some (.typeError,h') →
      Replay ops h [r.record .typeError] h'
  | thrown {D : Type} {r : Request D} : r.invoke ops h = some (.throwValue e,h') →
      Replay ops h [r.record (.throwValue e)] h'

variable {ops : Ops S} {h after : Heap S} {p : Plan A} {t : Trace S A} {es : List Event}

theorem Executes.replay (steps : Executes ops h p t) : Replay ops h t.events t.heap := by
  induction steps with
  | done | typeError => exact .done
  | failed hit => exact .failed hit
  | thrown hit => exact .thrown hit
  | next hit _ ih => exact .normal hit ih

theorem Replay.invariant (run : Replay ops h es after) (P : Heap S → Prop)
    (step : ∀ (D : Type) (r : Request D) (before : Heap S) (out : Outcome S D),
      P before → r.invoke ops before = some out → P out.2)
    (initial : P h) : P after := by
  induction run with
  | done => exact initial
  | normal hit _ ih => exact ih (step _ _ _ _ initial hit)
  | failed hit | thrown hit => exact step _ _ _ _ initial hit

def follow (first : Option (Trace S A)) (next : A → Heap S → Option (Trace S B)) :
    Option (Trace S B) :=
  match first with
  | none => none
  | some ⟨.normal x,h,events⟩ => (next x h).map (Trace.prepend events)
  | some ⟨.typeError,h,events⟩ => some ⟨.typeError,h,events⟩
  | some ⟨.throwValue e,h,events⟩ => some ⟨.throwValue e,h,events⟩

theorem follow_congr (first : Option (Trace S A))
    {f g : A → Heap S → Option (Trace S B)} (same : ∀ x h, f x h = g x h) :
    follow first f = follow first g := by
  cases first with
  | none => rfl
  | some t =>
    obtain ⟨result,h,es⟩ := t
    cases result with
    | normal x => rw [follow,follow,same]
    | _ => rfl

theorem follow_prepend (front : List Event) (first : Option (Trace S A))
    (next : A → Heap S → Option (Trace S B)) :
    follow (first.map (Trace.prepend front)) next =
      (follow first next).map (Trace.prepend front) := by
  cases first with
  | none => rfl
  | some t =>
    obtain ⟨result,h,es⟩ := t
    cases result with
    | normal x =>
      simp only [Option.map_some,Trace.prepend,follow]
      cases next x h <;> simp only [Option.map_some,Option.map_none,Trace.prepend,List.append_assoc]
    | _ => rfl

theorem follow_assoc (first : Option (Trace S A)) (f : A → Heap S → Option (Trace S B))
    (g : B → Heap S → Option (Trace S C)) :
    follow (follow first f) g = follow first (fun x h => follow (f x h) g) := by
  cases first with
  | none => rfl
  | some t =>
    obtain ⟨result,h,es⟩ := t
    cases result with
    | normal x => exact follow_prepend es (f x h) g
    | _ => rfl

theorem Plan.run_bind (ops : Ops S) (h : Heap S) (p : Plan A) (next : A → Plan B) :
    (p.bind next).run ops h = follow (p.run ops h) (fun x h' => (next x).run ops h') := by
  induction p generalizing h with
  | done x =>
    rw [Plan.bind,Plan.run,follow]
    cases (next x).run ops h <;> rfl
  | typeError => rfl
  | step r k ih =>
    rw [Plan.bind,Plan.run,Plan.run]
    cases r.invoke ops h with
    | none => rfl
    | some out =>
      obtain ⟨completion,h'⟩ := out
      cases completion with
      | normal x =>
        simp only
        rw [ih,follow_prepend]
      | _ => rfl

def each (action : X → Plan Unit) : List X → Plan Unit
  | [] => .done ()
  | x :: xs => (action x).bind (fun _ => each action xs)

theorem each_append (ops : Ops S) (h : Heap S) (action : X → Plan Unit) (xs ys : List X) :
    (each action (xs ++ ys)).run ops h =
      follow ((each action xs).run ops h) (fun _ h' => (each action ys).run ops h') := by
  induction xs generalizing h with
  | nil =>
    rw [List.nil_append,each,Plan.run,follow]
    cases (each action ys).run ops h <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append,each,Plan.run_bind,follow_assoc]
    exact follow_congr _ (fun _ h' => ih h')

theorem each_failed (action : X → Plan Unit) (xs ys : List X)
    (stop : (each action xs).run ops h = some ⟨.typeError,after,es⟩) :
    (each action (xs ++ ys)).run ops h = some ⟨.typeError,after,es⟩ := by
  rw [each_append,stop]
  rfl

theorem each_thrown (action : X → Plan Unit) (xs ys : List X) {err : Value}
    (stop : (each action xs).run ops h = some ⟨.throwValue err,after,es⟩) :
    (each action (xs ++ ys)).run ops h = some ⟨.throwValue err,after,es⟩ := by
  rw [each_append,stop]
  rfl

end JsProof.Objects.Assign
