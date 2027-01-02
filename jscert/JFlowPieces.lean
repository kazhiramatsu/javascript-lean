import JFlowJournal

/-!
A statement can either leave the function or reach a continuation.
A normal result records all externally visible writes in order. A list
inside a lexical scope only promises the projection below its first frame.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Pieces
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings
abbrev Outcome := Except Answer Journal.Log
def exit : Outcome → Flow.Exit Unit
  | .ok _ => .ok ()
  | .error result => .error (Blocks.signal result)

def observe (whole : Bool) (s : World) := if whole then s else Journal.pop s

def Effect (whole : Bool) (keys : List String) (s t : World) : Outcome → Prop
  | .error _ => True
  | .ok xs => Journal.Valid keys xs ∧ observe whole t = observe whole (Journal.run s xs)

structure Checked (m : Module) (keys : List String) (rights : Rights)
    (whole : Bool) (p : Action Unit) where
  compute : InputsByName → Outcome
  needs : Contracts → Heap → InputsByName → Prop
  covered : ∀ {cs}, Permitted m cs → ∀ h input, needs cs h input
  runs : ∀ {cs s f}, needs cs s.heap f → Scope m s keys f rights →
    ∃ t, Runs (guarded m cs) p s (exit (compute f)) t ∧ t.heap = s.heap ∧
      t.frames.length = s.frames.length ∧ Effect whole keys s t (compute f)
  required : ∀ {cs s f out t}, Scope m s keys f rights → Runs (guarded m cs) p s out t →
    needs cs s.heap f

abbrev Piece (m : Module) (keys : List String) (rights : Rights) (a : Stmt) :=
  Checked m keys rights true (exec m a)
abbrev Body (m : Module) (keys : List String) (rights : Rights) (ss : List Stmt) :=
  Checked m keys rights false (execList m ss)

variable {m : Module} {s t : World} {keys : List String} {f : InputsByName} {rights : Rights}
  {ss : List Stmt} {a b : Stmt} {xs : Journal.Log} {cs : Contracts} {sys : Machine}

theorem advance (head : Piece m keys rights a) (frame : Scope m s keys f rights)
    (gate : head.needs cs s.heap f) (hit : head.compute f = .ok xs) :
    Runs (guarded m cs) (exec m a) s (.ok ()) (Journal.run s xs) ∧
      (Journal.run s xs).heap = s.heap ∧
      Scope m (Journal.run s xs) keys (Journal.applyTo f xs) rights := by
  obtain ⟨t,ran,same,_,effect⟩ := head.runs gate frame
  rw [hit] at ran effect
  obtain ⟨valid,eq⟩ := effect
  change t = Journal.run s xs at eq
  subst t
  exact ⟨ran,same,Journal.restored frame valid⟩

def boundary (out : Outcome) (f : InputsByName) (k : InputsByName → Answer) : Answer :=
  match out with
  | .error ended => ended
  | .ok xs => k (Journal.applyTo f xs)

def before (head : Piece m keys rights a) (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (a :: ss) rights where
  compute f := boundary (head.compute f) f tail.compute
  needs cs h f := head.needs cs h f ∧ after (head.compute f)
    (fun xs => tail.needs cs h (Journal.applyTo f xs))
  covered := by
    intro cs ok h f
    exact ⟨head.covered ok _ _,after_iff.mpr (fun _ _ => tail.covered ok _ _)⟩
  runs := by
    intro cs s f gate frame
    obtain ⟨u,ran,same,depth,eff⟩ := head.runs gate.1 frame
    cases hit : head.compute f with
    | error ended =>
      rw [hit] at ran
      exact ⟨u,Runs.abrupt ran,same,depth⟩
    | ok xs =>
      rw [hit] at ran eff
      obtain ⟨valid,eq⟩ := eff
      change u = Journal.run s xs at eq
      subst u
      have next := after_iff.mp gate.2 xs hit
      rw [← same] at next
      obtain ⟨t,later,heap,len⟩ := tail.runs next (Journal.restored frame valid)
      exact ⟨t,Runs.sequence ran later,heap.trans same,len.trans depth⟩
  required := by
    intro cs s f out t frame run
    rw [execList] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := head.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro xs hit
    obtain ⟨one,heap,scope⟩ := advance head frame gate hit
    rw [← heap]
    exact tail.required scope ((Application.next_iff one).mp run)

def empty : Body m keys rights [] where
  compute _ := .ok []
  needs _ _ _ := True
  covered := by intro _ _ _ _; trivial
  runs := by
    intro cs s f gate frame
    refine ⟨s,?_,rfl,rfl,Journal.Valid.nil,rfl⟩
    rw [execList]
    exact .done
  required := by intro _ _ _ _ _ _ _; trivial

def along (out : Outcome) (f : InputsByName) (k : InputsByName → Outcome) : Outcome :=
  match out with
  | .error ended => .error ended
  | .ok xs => (k (Journal.applyTo f xs)).map (xs ++ ·)

def cons (head : Piece m keys rights a) (tail : Body m keys rights ss) :
    Body m keys rights (a :: ss) where
  compute f := along (head.compute f) f tail.compute
  needs cs h f := head.needs cs h f ∧ after (head.compute f)
    (fun xs => tail.needs cs h (Journal.applyTo f xs))
  covered := by
    intro cs ok h f
    exact ⟨head.covered ok _ _,after_iff.mpr (fun _ _ => tail.covered ok _ _)⟩
  runs := by
    intro cs s f gate frame
    obtain ⟨u,ran,same,depth,eff⟩ := head.runs gate.1 frame
    cases hit : head.compute f with
    | error ended =>
      rw [hit] at ran
      exact ⟨u,Runs.abrupt ran,same,depth,trivial⟩
    | ok xs =>
      rw [hit] at ran eff
      obtain ⟨valid,eq⟩ := eff
      change u = Journal.run s xs at eq
      subst u
      have next := after_iff.mp gate.2 xs hit
      rw [← same] at next
      obtain ⟨t,later,heap,len,last⟩ := tail.runs next (Journal.restored frame valid)
      rw [along]
      cases val : tail.compute (Journal.applyTo f xs) with
      | error ended =>
        rw [val] at later
        exact ⟨t,Runs.sequence ran later,heap.trans same,len.trans depth,trivial⟩
      | ok ys =>
        rw [val] at later last
        refine ⟨t,Runs.sequence ran later,heap.trans same,len.trans depth,valid.append last.1,?_⟩
        rw [Journal.append]
        exact last.2
  required := by
    intro cs s f out t frame run
    rw [execList] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have gate := head.required frame first
    refine ⟨gate,after_iff.mpr ?_⟩
    intro xs hit
    obtain ⟨one,heap,scope⟩ := advance head frame gate hit
    rw [← heap]
    exact tail.required scope ((Application.next_iff one).mp run)

end JsProof.JSCert.FlowBridge.Pieces
