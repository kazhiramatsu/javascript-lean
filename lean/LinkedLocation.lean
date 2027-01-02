import LinkedSearch

/-! A diagnostic view of the existing machine. The tracker keeps positions
    outside the execution state. Only an actual transition into a function
    can supply the name and argument values of a reported invocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Linked
open Lean (Json toJson)

namespace Location

theorem history {p s t} (step : Step p s t) :
    t.history = match entry s t with
      | some (c,_) => c :: s.history
      | none => s.history := by
  cases step <;> rfl

def locate (p : Program) (v : Violation) : Option Site := do
  let f ← lookup p v.caller
  let target ← lookup p v.target
  if (v.args.map Value.kind == f.domain) = true ∧ condition f v.args = some true ∧
      (v.actual.map Value.kind == target.domain) = true ∧ condition target v.actual = some false then
    scan p v.target v.actual v.bound (start f v.args) (.start f.name)
  else none

/-- The machine reached the source call at this position before or on
    the step that entered its body. Argument evaluation lies in between. -/
def Opened (p : Program) (root s : State) (name : String) (offset : Nat) : Prop :=
  ∃ ρ args k tr, Path p root (.eval ρ (.call name offset args) k tr) ∧
    Path p (.eval ρ (.call name offset args) k tr) s

def First (p : Program) (v : Violation) (root : State) (site : Site) : Prop :=
  ∃ s t, Opened p root s v.target site.offset ∧ occurs v s.history = false ∧
    tick p s = some t ∧ t.history = ⟨v.target,v.actual⟩ :: s.history

/-- The pending call and its eventual entry have the same continuation
depth, including when other calls finish while evaluating arguments. -/
def OpenAt (p : Program) (root s : State) (name : String) (offset depth : Nat) : Prop :=
  ∃ ρ args k tr, k.length = depth ∧ Path p root (.eval ρ (.call name offset args) k tr) ∧
    Path p (.eval ρ (.call name offset args) k tr) s

structure Entered (p : Program) (root s t : State) (name : String) (offset : Nat)
    (args : Args) (depth : Nat) : Prop where
  call : OpenAt p root s name offset depth
  ticked : tick p s = some t
  event : entry s t = some (⟨name,args⟩,depth)
  recorded : t.history = ⟨name,args⟩ :: s.history

/-- A root-first chain of real call entries. Consecutive frames have the
same intermediate function and the path between their entry transitions
is part of the proof. Non-ancestor calls may execute along those paths. -/
inductive Trace (p : Program) (root : State) (origin : String) :
    State → String → List Hop → Prop where
  | start : Path p root s → Trace p root origin s origin []
  | push : Trace p root origin s caller frames →
      Entered p root s t name offset args depth → Path p t u →
      Trace p root origin u name (frames ++ [⟨caller,name,offset⟩])

-- The operational stack is innermost first. Each saved activation retains
-- the actual transition and the prefix that was active at that time.
private inductive Active (p : Program) (root : State) (origin : String) :
    State → List (Hop × Nat) → Prop where
  | start : Path p root s → Active p root origin s []
  | push : Active p root origin s outer →
      Entered p root s t name offset args depth → Path p t u →
      Active p root origin u ((⟨current origin outer,name,offset⟩,depth) :: outer)

variable {p : Program} {v : Violation} {root s t u : State} {site : Site}
  {name origin : String} {args : Args} {depth offset : Nat}

theorem Entered.opened (h : Entered p root s t name offset args depth) :
    Opened p root s name offset := by
  obtain ⟨ρ,exprs,k,tr,_,before,after⟩ := h.call
  exact ⟨ρ,exprs,k,tr,before,after⟩

/-- The observed event is an actual jump into a function body. In
particular a pending call with an abruptly completed argument cannot
supply this event. -/
theorem Entered.body (h : Entered p root s t name offset args depth) :
    ∃ f k, f.name = name ∧ k.length = depth ∧ t = enter f args k s.history := by
  have edge := tick_spec.mpr h.ticked
  have event := h.event
  cases edge <;> try contradiction
  all_goals
    cases event
    exact ⟨_,_,rfl,rfl,rfl⟩

theorem Trace.each {frames : List Hop} (trace : Trace p root origin t name frames) :
    ∀ hop ∈ frames, ∃ s t args depth, Entered p root s t hop.target hop.offset args depth := by
  induction trace with
  | start => exact fun _ h => nomatch h
  | push _ arrival _ ih =>
    intro hop mem
    rcases List.mem_append.mp mem with earlier | last
    · exact ih hop earlier
    · cases last with
      | head => exact ⟨_,_,_,_,arrival⟩
      | tail _ h => cases h

private def Saved (p : Program) (root s : State) (xs : List Mark) :=
  ∀ a ∈ xs, OpenAt p root s a.target a.offset a.depth

private theorem append (a : Path p root s) (b : Path p s t) : Path p root t := by
  induction a with
  | refl => exact b
  | more first _ ih => exact .more first (ih b)

private theorem snoc (path : Path p root s) (step : Step p s t) : Path p root t :=
  append path (.more step .refl)

private theorem Active.trace {frames} (active : Active p root origin s frames) :
    Trace p root origin s (current origin frames) (frames.map Prod.fst).reverse := by
  induction active with
  | start path => exact .start path
  | push _ entered after ih =>
    rw [List.map_cons,List.reverse_cons]
    exact .push ih entered after

private theorem Active.advance {frames} (active : Active p root origin s frames)
    (path : Path p s t) : Active p root origin t frames := by
  cases active with
  | start before => exact .start (append before path)
  | push before entered after => exact .push before entered (append after path)

private theorem Active.pop {frames} (active : Active p root origin s frames)
    (n : Nat) : Active p root origin s (frames.dropWhile (·.2 == n)) := by
  induction frames with
  | nil => exact active
  | cons frame rest ih =>
    rw [List.dropWhile_cons]
    split
    · apply ih
      cases active with
      | push prev arrival after => exact prev.advance (.more (tick_spec.mpr arrival.ticked) after)
    · exact active

private theorem preparedActive {m : Tracker} (active : Active p root m.origin s m.active) :
    (prepare m s).origin = m.origin ∧ Active p root m.origin s (prepare m s).active := by
  cases s with
  | eval ρ e k tr => cases e <;> exact ⟨rfl,active⟩
  | resume out k tr =>
    have popped := active.pop k.length
    cases out with
    | ret => exact ⟨rfl,popped⟩
    | rangeError =>
      cases k with
      | nil => exact ⟨rfl,popped⟩
      | cons fr k => cases fr <;> exact ⟨rfl,popped⟩

private theorem forward {xs : List Mark} (ok : Saved p root s xs) (step : Step p s t) :
    Saved p root t xs := by
  intro a mem
  obtain ⟨ρ,args,k,tr,level,pre,rest⟩ := ok a mem
  exact ⟨ρ,args,k,tr,level,pre,snoc rest step⟩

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
      | head => exact ⟨ρ,args,k,tr,rfl,path,.refl⟩
      | tail _ rest => exact ok _ rest
    | _ => exact ok
  | resume out k tr =>
    cases out with
    | ret => exact ok
    | rangeError =>
      cases k with
      | nil => exact ok
      | cons fr k => cases fr <;> first | exact ok | exact tail ok

/-- The final edge uses the requested arguments and is the first such
entry. The prefix ends at its caller immediately before that transition. -/
def Reported (p : Program) (v : Violation) (root : State) (origin : String) (site : Site) : Prop :=
  ∃ s t depth, Trace p root origin s site.caller site.parents ∧
    occurs v s.history = false ∧ Entered p root s t v.target site.offset v.actual depth

theorem Reported.first (h : Reported p v root origin site) : First p v root site := by
  obtain ⟨s,t,_,_,fresh,arrival⟩ := h
  exact ⟨s,t,arrival.opened,fresh,arrival.ticked,arrival.recorded⟩

theorem Reported.trace (h : Reported p v root origin site) :
    ∃ t, Trace p root origin t v.target (site.frames v.target) := by
  obtain ⟨_,t,_,prefixTrace,_,arrival⟩ := h
  exact ⟨t,.push prefixTrace arrival .refl⟩

private theorem first {n : Nat} {m : Tracker} (path : Path p root s)
    (ok : Saved p root s m.pending) (active : Active p root m.origin s m.active)
    (fresh : occurs v s.history = false)
    (found : scan p v.target v.actual n s m = some site) : Reported p v root m.origin site := by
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
      obtain ⟨same,parents⟩ := preparedActive active
      rw [← same] at parents ⊢
      rw [edge] at found
      dsimp only at found
      cases ev : entry s t with
      | none =>
        rw [ev] at log found
        dsimp only at log found
        exact ih (snoc path step) (forward ready step) (parents.advance (.more step .refl))
          (log.symm ▸ fresh) found
      | some pair =>
        obtain ⟨⟨callee,vs⟩,d⟩ := pair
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
            have marked := ready mark (.head _)
            rw [agrees.2,agrees.1] at marked
            have entered : Entered p root s t callee mark.offset vs d := ⟨marked,edge,ev,log⟩
            split at found
            · rename_i matchCall
              obtain ⟨rfl,rfl⟩ := matchCall
              cases found
              exact ⟨s,t,d,parents.trace,fresh,entered⟩
            · rename_i mismatch
              have still : occurs v t.history = false := by
                rw [log,occurs,decide_eq_false mismatch,fresh]
                rfl
              let r := prepare m s
              let hop := Hop.mk (current r.origin r.active) callee mark.offset
              exact ih (m := ⟨r.origin,(hop,d) :: r.active,rest⟩)
                (snoc path step) (forward (tail ready) step) (.push parents entered .refl)
                still found

/-- Shared with the single-file diagnostic. This records what execution
entered without changing whether any contract has been certified. -/
theorem scanned {f : Function}
    (found : scan p v.target v.actual v.bound (start f v.args) (.start f.name) = some site) :
    Reported p v (start f v.args) f.name site :=
  first (m := .start f.name) .refl (fun _ h => nomatch h) (.start .refl) rfl found

private theorem kinds {xs ys : List Kind} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases x <;> cases y <;> try contradiction
      all_goals exact congrArg _ (ih h)

/-- Keep the caller's qualified name as the root of the chain. -/
theorem observed_trace (found : locate p v = some site) :
    ∃ f target, lookup p v.caller = some f ∧ lookup p v.target = some target ∧
      Admits f v.args ∧ Typed target v.actual ∧ condition target v.actual = some false ∧
      Reported p v (start f v.args) v.caller site := by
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
        have eq : f.name = v.caller :=
          of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == v.caller) caller)
        have report := scanned (v := v) (f := f) found
        rw [eq] at report
        exact ⟨f,target,rfl,rfl,⟨kinds inputs,admitted⟩,kinds actual,rejected,report⟩
      · contradiction

/-- The first matching invocation of the indicated caller run was actually
    entered and its target rejected the concrete arguments. -/
theorem observed (found : locate p v = some site) :
    ∃ f target, lookup p v.caller = some f ∧ lookup p v.target = some target ∧
      Admits f v.args ∧ Typed target v.actual ∧ condition target v.actual = some false ∧
      First p v (start f v.args) site := by
  obtain ⟨f,target,left,right,admits,typed,rejects,report⟩ := observed_trace found
  exact ⟨f,target,left,right,admits,typed,rejects,report.first⟩

theorem observed_frames (found : locate p v = some site) :
    ∃ f, lookup p v.caller = some f ∧ ∀ hop ∈ site.frames v.target,
      ∃ s t vs depth, Opened p (start f v.args) s hop.target hop.offset ∧
        tick p s = some t ∧ entry s t = some (⟨hop.target,vs⟩,depth) ∧
        t.history = ⟨hop.target,vs⟩ :: s.history ∧
        ∃ g k, g.name = hop.target ∧ k.length = depth ∧ t = enter g vs k s.history := by
  obtain ⟨f,_,lookupF,_,_,_,_,report⟩ := observed_trace found
  obtain ⟨_,trace⟩ := report.trace
  refine ⟨f,lookupF,fun hop mem => ?_⟩
  obtain ⟨s,t,vs,d,arrival⟩ := trace.each hop mem
  exact ⟨s,t,vs,d,arrival.opened,arrival.ticked,arrival.event,arrival.recorded,arrival.body⟩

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
