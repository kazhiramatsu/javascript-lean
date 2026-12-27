import Test262AsyncGeneratorBrandTask

/-!
The semantic execution has no budget and never reads the audit log. A successful observation requires one normal report, correct inputs at each reaction and exactly one visit to every registered site. The observed sequence may be in any order. The FIFO determines the actual order, independently of these checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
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


structure Log where
  actor : Actor
  jobs : List Job := []
  deriving Repr

abbrev World := AsyncEdge.World Site Log

def Program.initial (p : Program) : Log := ⟨{remaining := p.calls.length},[]⟩

def Program.advance (p : Program) (_ : Nat) (s : Log) (j : Job) : Option (Log × Ops) := do
  let (data,ops) ← react p.calls.length s.actor j
  return (⟨data,s.jobs ++ [j]⟩,ops)

def verified (n : Nat) : Job → Bool
  | (.inspect i ctor,r) => decide (r = fault i) && ctor.accepts
  | (.collect _,r) | (.done,r) => decide (r = Async.unitResult)
  | (.pass,r) => decide (r = array n)

def checked (n : Nat) : List Job → Bool
  | [] => true
  | j :: js => verified n j && checked n js

def Program.accept (p : Program) (s : Log) : Bool :=
  decide (s.actor.reports = [Async.undef]) && checked p.calls.length s.jobs &&
    covered (s.jobs.map tag) p.sites

def Program.driver (p : Program) : AsyncEdge.Driver Site Log :=
  ⟨some (p.initial,p.commands),p.advance,p.accept⟩

def Program.Passes (p : Program) := p.driver.Passes

def Program.check (p : Program) := p.driver.check p.sites.length

theorem observed {p : Program} {s t : World} {js : List Job}
    (e : AsyncEdge.Execution p.driver s js t) : t.data.jobs = js := by
  have h := e.post (fun _ => True) Log.jobs (fun j => j)
    (by intro l ops start; cases start; exact ⟨trivial,rfl⟩)
    (by
      intro fuel l j _ _ ok _
      change p.advance fuel l j = _ at ok
      unfold Program.advance at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := AsyncEdge.bind_some ok
      cases ok
      exact ⟨trivial,rfl⟩)
  -- Reduce the identity projection by spine induction. The generic
  -- List.map_id lemma imports quotient soundness through its proof.
  have project : ∀ xs : List Job, xs.map (fun j => j) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons j rest ih => exact congrArg (List.cons j) ih
  exact h.2.trans (project js)

end JsProof.Test262.AsyncGeneratorBrand
