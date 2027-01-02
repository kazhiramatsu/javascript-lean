import LinkedSearch

/-! A diagnostic view of the existing machine. The tracker keeps positions
    outside the execution state. Only an actual transition into a function
    can supply the name and argument values of a reported invocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Linked
open Lean (Json toJson)

namespace Location

structure Site where
  caller : String
  offset : Nat
  ancestors : List String

private structure Mark where
  target : String
  offset : Nat
  depth : Nat

private structure Tracker where
  -- Both lists have the innermost frame first. Depth is the number of
  -- continuations below the call, excluding its own argument frame.
  active : List (String × Nat)
  pending : List Mark

private def prepare (m : Tracker) : State → Tracker
  | .eval _ (.call name i _) k _ => {m with pending := ⟨name,i,k.length⟩ :: m.pending}
  | .eval .. => m
  | .resume out k _ =>
    -- Several tail callers can finish at this same continuation depth.
    let active := m.active.dropWhile (·.2 == k.length)
    match out, k with
    | .rangeError, .arg .. :: _ => ⟨active,m.pending.tail⟩
    | _, _ => {m with active}

/-- Obtain actual arguments from the next history. An argument expression
    may have called other functions or aborted before reaching this point. -/
def entry : State → State → Option (Invocation × Nat)
  | .eval _ (.call _ _ []) k _, t
  | .resume (.ret _) (.arg _ _ [] _ :: k) _, t =>
    t.history.head?.map (fun c => (c,k.length))
  | _, _ => none

theorem history {p s t} (step : Step p s t) :
    t.history = match entry s t with
      | some (c,_) => c :: s.history
      | none => s.history := by
  cases step <;> rfl

private def scan (p : Program) (v : Violation) : Nat → State → Tracker → Option Site
  | 0, _, _ => none
  | n+1, s, m =>
    match tick p s with
    | none => none
    | some t =>
      let ready := prepare m s
      match entry s t with
      | none => scan p v n t ready
      | some (call,depth) =>
        match ready.pending with
        | [] => none
        | mark :: rest =>
          if ¬ (mark.depth = depth ∧ mark.target = call.name) then none
          else if call.name = v.target ∧ call.args = v.actual then
            match ready.active with
            | [] => none
            | (caller,_) :: outer => some ⟨caller,mark.offset,(outer.map Prod.fst).reverse⟩
          else scan p v n t ⟨(call.name,depth) :: ready.active,rest⟩

def locate (p : Program) (v : Violation) : Option Site := do
  let f ← lookup p v.caller
  let target ← lookup p v.target
  if (v.args.map Value.kind == f.domain) = true ∧ condition f v.args = some true ∧
      (v.actual.map Value.kind == target.domain) = true ∧ condition target v.actual = some false then
    scan p v v.bound (start f v.args) ⟨[(f.name,0)],[]⟩
  else none

/-- The machine reached the source call at this position before or on
    the step that entered its body. Argument evaluation lies in between. -/
def Opened (p : Program) (root s : State) (name : String) (offset : Nat) : Prop :=
  ∃ ρ args k tr, Path p root (.eval ρ (.call name offset args) k tr) ∧
    Path p (.eval ρ (.call name offset args) k tr) s

def First (p : Program) (v : Violation) (root : State) (site : Site) : Prop :=
  ∃ s t, Opened p root s v.target site.offset ∧ occurs v s.history = false ∧
    tick p s = some t ∧ t.history = ⟨v.target,v.actual⟩ :: s.history

variable {p : Program} {v : Violation} {root s t : State} {site : Site}

private def Saved (p : Program) (root s : State) (xs : List Mark) :=
  ∀ a ∈ xs, Opened p root s a.target a.offset

private theorem snoc (path : Path p root s) (step : Step p s t) : Path p root t := by
  induction path with
  | refl => exact .more step .refl
  | more first _ ih => exact .more first (ih step)

private theorem forward {xs : List Mark} (ok : Saved p root s xs) (step : Step p s t) :
    Saved p root t xs := by
  intro a mem
  obtain ⟨ρ,args,k,tr,pre,rest⟩ := ok a mem
  exact ⟨ρ,args,k,tr,pre,snoc rest step⟩

private theorem tail {xs : List Mark} (ok : Saved p root s xs) : Saved p root s xs.tail := by
  cases xs with
  | nil => exact ok
  | cons a rest => exact fun b h => ok b (.tail a h)

private theorem prepared {m : Tracker} (path : Path p root s) (ok : Saved p root s m.pending) :
    Saved p root s (prepare m s).pending := by
  cases s with
  | eval ρ e k tr =>
    cases e with
    | call name pos args =>
      intro a h
      cases h with
      | head => exact ⟨ρ,args,k,tr,path,.refl⟩
      | tail _ rest => exact ok _ rest
    | _ => exact ok
  | resume out k tr =>
    cases out with
    | ret => exact ok
    | rangeError =>
      cases k with
      | nil => exact ok
      | cons fr k => cases fr <;> first | exact ok | exact tail ok

private theorem first {n : Nat} {m : Tracker} (path : Path p root s)
    (ok : Saved p root s m.pending) (fresh : occurs v s.history = false)
    (found : scan p v n s m = some site) : First p v root site := by
  induction n generalizing s m with
  | zero => cases found
  | succ n ih =>
    rw [scan] at found
    cases edge : tick p s with
    | none => rw [edge] at found; cases found
    | some t =>
      have step := tick_spec.mpr edge
      have log := history step
      have ready := prepared path ok
      rw [edge] at found
      dsimp only at found
      cases ev : entry s t with
      | none =>
        rw [ev] at log found
        dsimp only at log found
        exact ih (snoc path step) (forward ready step) (log.symm ▸ fresh) found
      | some pair =>
        obtain ⟨⟨name,args⟩,depth⟩ := pair
        rw [ev] at log found
        dsimp only at log found
        cases pending : (prepare m s).pending with
        | nil => rw [pending] at found; cases found
        | cons mark rest =>
          rw [pending] at ready found
          dsimp only at found
          split at found
          · contradiction
          · rename_i matchesDepth
            have agrees := Decidable.of_not_not matchesDepth
            split at found
            · rename_i matchCall
              obtain ⟨rfl,rfl⟩ := matchCall
              split at found
              · contradiction
              · cases found
                have marked := ready mark (.head _)
                rw [agrees.2] at marked
                exact ⟨s,t,marked,fresh,edge,log⟩
            · rename_i mismatch
              have still : occurs v t.history = false := by
                rw [log,occurs,decide_eq_false mismatch,fresh]
                rfl
              exact ih (snoc path step) (forward (tail ready) step) still found

private theorem kinds {xs ys : List Kind} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases x <;> cases y <;> try contradiction
      all_goals exact congrArg _ (ih h)

/-- The first matching invocation of the indicated caller run was actually
    entered and its target rejected the concrete arguments. -/
theorem observed (found : locate p v = some site) :
    ∃ f target, lookup p v.caller = some f ∧ lookup p v.target = some target ∧
      Admits f v.args ∧ Typed target v.actual ∧ condition target v.actual = some false ∧
      First p v (start f v.args) site := by
  rw [locate] at found
  cases caller : lookup p v.caller with
  | none => rw [caller] at found; cases found
  | some f =>
    cases callee : lookup p v.target with
    | none => rw [caller,callee] at found; cases found
    | some target =>
      rw [caller,callee] at found
      dsimp only [bind,Option.bind] at found
      split at found
      · rename_i checks
        obtain ⟨inputs,admitted,actual,rejected⟩ := checks
        exact ⟨f,target,rfl,rfl,⟨kinds inputs,admitted⟩,kinds actual,rejected,
          first (m := ⟨[(f.name,0)],[]⟩) .refl (fun _ h => nomatch h) rfl found⟩
      · contradiction

def Site.json (place : Site) (target : String) : Json := Json.mkObj [
  ("caller",.str place.caller), ("target",.str target), ("offset",toJson place.offset),
  ("stack",toJson (place.ancestors ++ [place.caller]))]

end Location

def explain (g : Graph) (e : Evidence) : Json :=
  match e with
  | .tickets _ => .null
  | .violation v =>
    match Location.locate g.program v with
    | none => .null
    | some place => place.json v.target

/-- Display the postcondition for each refuted ticket on the very same
    witness. No samples or expected values are read from an external report. -/
def expectedExamples (g : Graph) (e : Evidence) : Json :=
  match e with
  | .violation _ => Json.mkObj []
  | .tickets ts => Json.mkObj (ts.filterMap fun t => do
      let .refuted _ := t.answer | none
      let f ← lookup g.program t.name
      return (t.name,toJson ((expected f t.sample).map Completion.json)))

def diagnosticEcho (raw : String) (g : Graph) (e : Evidence) : Json :=
  ((echo raw g e).setObjVal! "site" (explain g e)).setObjVal! "expected" (expectedExamples g e)

end JsProof.Linked
