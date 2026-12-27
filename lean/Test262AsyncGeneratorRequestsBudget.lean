import Test262AsyncGeneratorRequestsReact

/-!
The driver records every job, including default promise forwarding and the hidden await continuations. Acceptance requires each declared reaction site exactly once. This is an additional operational guarantee. No order of the sites is prescribed. Neither the job handler nor the underlying queue consumes a counter or a list of allowed sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def extract (x : Site) : List Site → Option (List Site)
  | [] => none
  | y :: ys => if x = y then some ys else do return y :: (← extract x ys)

def covered : List Site → List Site → Bool
  | [],xs => xs.isEmpty
  | x :: rest,xs =>
    match extract x xs with
    | none => false
    | some remaining => covered rest remaining

theorem extracted {x : Site} {xs ys : List Site} (found : extract x xs = some ys) :
    List.Perm (x :: ys) xs := by
  induction xs generalizing ys with
  | nil => cases found
  | cons y rest ih =>
    rw [extract] at found
    by_cases eq : x = y
    · rw [ite_eq_left eq] at found
      cases found; subst y
      exact List.Perm.refl _
    · rw [ite_eq_right eq] at found
      obtain ⟨_,next,found⟩ := AsyncEdge.bind_some found
      cases found
      exact (List.Perm.swap y x _).trans (.cons y (ih next))

theorem covered_order {actual declared : List Site} (ok : covered actual declared = true) :
    List.Perm actual declared := by
  induction actual generalizing declared with
  | nil =>
    cases declared with
    | nil => exact .nil
    | cons => cases ok
  | cons x rest ih =>
    rw [covered] at ok
    cases h : extract x declared with
    | none => rw [h] at ok; cases ok
    | some remaining =>
      rw [h] at ok
      exact (List.Perm.cons x (ih ok)).trans (extracted h)

structure State where
  actor : Actor
  history : List Site := []
  deriving Repr

abbrev World := AsyncEdge.World Tag State

def launch (p : Program) : State × Ops := (⟨p.start.1,[]⟩,p.start.2)

def advance (fresh : Nat) (s : State) (j : Job) : Option (State × Ops) := do
  let (next,ops) ← dispatch fresh s.actor j
  return (⟨next,s.history ++ [site j]⟩,ops)

def Program.accept (p : Program) (s : State) : Bool :=
  passed s.actor.log.witnesses && decide (s.actor.log.reports = [Async.undef]) &&
  s.actor.log.waiting.isEmpty && s.actor.stream.buffer.pending.isEmpty &&
  !s.actor.stream.executing && s.actor.stream.code.isEmpty && covered s.history p.sites

def Program.driver (p : Program) : AsyncEdge.Driver Tag State :=
  ⟨some (launch p),advance,p.accept⟩

def Program.Passes (p : Program) := p.driver.Passes

def Program.check (p : Program) := p.driver.check p.sites.length

end JsProof.Test262.AsyncGeneratorRequests
