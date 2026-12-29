import Test262AnnexScriptWrites

/-!
A single relation varies the payload returned by the selected lexical declaration. Reinterpreting that payload cannot change the verified assertion trace, final heap or captured references. A terminal switch is detected separately for additional Script completion diagnostics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexScript
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block Slot Command Code Outcome Probe Source
  enter allocate get invoke Step Trace Instantiated Installed claims)
open ScopeEval (allowed)
open AnnexProperty (permit)

/-- Reinterpret the discarded completion of a block dynamically.
A policy may observe both the selected form and the resulting state. -/
abbrev Policy := Block → State → Option V

def payload (policy : Policy) (c : Command) (v : Option V) (t : State) :=
  match c with
  | .block b => policy b t
  | _ => v

inductive Follows (policy : Policy) (home : Home) :
    Code → Option V → State → Outcome → Prop
  | nil : Follows policy home [] prior s (prior,s)
  | cons : Step home s c (v,t) →
      Follows policy home body (AnnexEval.carry prior (payload policy c v t)) t out →
      Follows policy home (c::body) prior s out

def standard : Policy := fun b _ => AnnexEval.blockValue b.form

theorem step_payload (h : Step home s c (v,t)) : payload standard c v t = v := by
  cases h <;> rfl

theorem follows_iff : Follows standard home cs prior s out ↔ Trace home cs prior s out := by
  constructor
  · intro done
    induction done with
    | nil => exact .nil
    | cons step _ ih => rw [step_payload step] at ih;exact .cons step ih
  · intro done
    induction done with
    | nil => exact .nil
    | cons step _ ih => exact .cons step (by rw [step_payload step];exact ih)

theorem Follows.change (done : Follows policy home body prior s out)
    (other : Policy) (initial : Option V) :
    ∃ value, Follows other home body initial s (value,out.2) := by
  induction done generalizing initial with
  | nil => exact ⟨initial,.nil⟩
  | @cons _ c v t rest _ _ step _ ih =>
    obtain ⟨value,more⟩ := ih (AnnexEval.carry initial (payload other c v t))
    exact ⟨value,.cons step more⟩

theorem Follows.state (done : Follows policy home body prior s out)
    (comparison : Follows other home body value s second) : out.2 = second.2 := by
  obtain ⟨_,a⟩ := done.change standard none
  obtain ⟨_,b⟩ := comparison.change standard none
  have eq := congrArg Prod.snd ((follows_iff.mp a).unique (follows_iff.mp b))
  exact eq

theorem Follows.verified (done : Follows policy home body prior s out)
    (fresh : AnnexBarrier.Cell home .f start none) (init : Instantiated home false body start s)
    (declared : Name.f ∈ AnnexEval.legacy body) :
    out.2.checked = start.checked + claims body ∧ (final body).atCell home out.2 := by
  obtain ⟨_,a⟩ := done.change standard none
  have t := follows_iff.mp a
  have result := outcome fresh init declared t
  exact ⟨t.count.trans (congrArg (· + claims body) init.count),result⟩

/-- Detect a terminal switch even if its completion is carried through
one or more empty top-level declaration statements. -/
def terminal : Code → Bool → Bool
  | [],seen => seen
  | .block b :: cs,seen => terminal cs (match b.form with
      | .block => seen
      | .selectedCase | .fallback => true
      | _ => false)
  | .assertion _ :: cs,_ | .save _ :: cs,_ => terminal cs false
  | _ :: cs,seen => terminal cs seen

def published : Policy := fun b s =>
  match b.form with
  | .selectedCase | .fallback => get s .global .f
  | _ => standard b s

theorem published_eq (step : Step .global s c (v,t))
    (prev other : Option V)
    (same : prev = other ∨ seen = true) (endOk : terminal (c::cs) seen = false) :
    ∃ next, terminal cs next = false ∧
    (AnnexEval.carry prev v = AnnexEval.carry other (payload published c v t) ∨ next = true) := by
  cases step with
  | declaration => exact ⟨_,endOk,same⟩
  | assign => exact ⟨_,endOk,same⟩
  | check => exact ⟨false,endOk,.inl rfl⟩
  | capture ok =>
    obtain ⟨_,_,rfl,_⟩ := AnnexEval.saved ok
    exact ⟨false,endOk,.inl rfl⟩
  | block selected installed =>
    rename_i b
    cases b with
    | mk f lit =>
      cases f <;> first
        | exact ⟨seen,endOk,same⟩
        | exact ⟨false,endOk,.inl rfl⟩
        | exact ⟨true,endOk,.inr rfl⟩

theorem agreement (steps : Trace .global cs prior s out) (other : Option V)
    (same : prior = other ∨ seen = true) (endOk : terminal cs seen = false) :
    Follows published .global cs other s out := by
  induction steps generalizing other seen with
  | nil =>
    cases same with
    | inl eq => rw [← eq]; exact .nil
    | inr eq => cases eq.symm.trans endOk
  | cons op _ ih =>
    obtain ⟨_,next,agree⟩ := published_eq op _ other same endOk
    exact .cons op (ih _ agree next)

def Carries (v : Option V) (s : State) := ∃ i r, v = some (.object i) ∧ Saved s i r

theorem carries_later (saved : Carries prior s)
    (h : Step .global s c (v,t)) : Carries prior t := by
  obtain ⟨i,r,rfl,keep⟩ := saved
  exact ⟨i,r,rfl,keep.step h⟩

theorem carries_step (op : Step .global s c (v,t)) (prior : Option V)
    (before : seen = true → Carries prior s) (tail : terminal (c::cs) seen = true) :
    ∃ next, terminal cs next = true ∧
      (next = true → Carries (AnnexEval.carry prior (payload published c v t)) t) := by
  have later : seen = true → Carries prior t := fun h => carries_later (before h) op
  cases op with
  | declaration => exact ⟨seen,tail,later⟩
  | assign => exact ⟨seen,tail,later⟩
  | check => exact ⟨false,tail,fun h => nomatch h⟩
  | capture => exact ⟨false,tail,fun h => nomatch h⟩
  | block selected installedHere =>
    have held : Carries (AnnexEval.carry prior (get t .global .f)) t := by
      rw [installedHere.target]
      exact ⟨_,_,rfl,installed installedHere⟩
    rename_i b
    cases b with
    | mk f lit =>
      cases f <;> first
        | exact ⟨seen,tail,later⟩
        | exact ⟨false,tail,fun h => nomatch h⟩
        | exact ⟨true,tail,fun _ => held⟩

theorem diagnostic (steps : Follows published .global cs prior s out)
    (before : seen = true → Carries prior s) (tail : terminal cs seen = true) :
    Carries out.1 out.2 := by
  induction steps generalizing seen with
  | nil => exact before tail
  | cons op _ ih =>
    obtain ⟨_,next,keep⟩ := carries_step op _ before tail
    exact ih keep next

theorem alternate_result (steps : Trace .global cs none s out) (tail : terminal cs false = true) :
    ∃ i r, Follows published .global cs none s (some (.object i),out.2) ∧ Saved out.2 i r := by
  obtain ⟨_,trace⟩ := (follows_iff.mpr steps).change published none
  obtain ⟨i,r,eq,keep⟩ := diagnostic (seen := false) trace (fun h => nomatch h) tail
  dsimp only at eq
  cases eq
  exact ⟨_,_,trace,keep⟩

end JsProof.Test262.AnnexScript
