import Test262TemporalBoundaryList

/-!
The global variables and the lexical constants coexist. Show that a
declaration or initialization at a different key cannot introduce a
shadowing binding. The top-level target begins with no own variables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

open TopLevel (find)
open TemporalDay (unique)

def keys (xs : List (String × α)) := xs.map (fun x => key x.1)
def calendarBinding (p : Params) : Bindings :=
  if p.system = .iso then [] else [(key "calendar",str p.system.name)]

def Program.lexical (p : Program) : List Key :=
  (calendarBinding p.params).map Prod.fst ++ [key "options"] ++ keys p.durations ++ [key "durations"] ++
  keys p.dates ++ [key "dates"]

def bindings (p : Params) (opt i j : ObjectId) (ds : List (Entry Amount))
    (xs : List (Entry Start)) : Bindings :=
  calendarBinding p ++ [(key "options",.object opt)] ++ ds.map Entry.binding ++
    [(key "durations",.object i)] ++ xs.map Entry.binding ++ [(key "dates",.object j)]

variable {q : Key} {e f : Env} {strict : Bool} {names : List Key} {bs : Bindings}

theorem declareOther (h : TemporalDay.Declare (.script strict) e names f) (outside : q ∉ names) :
    find q f.locals = find q e.locals := by
  induction h with
  | done => rfl
  | more step _ ih =>
    rw [List.mem_cons] at outside
    have ne := Ne.symm (fun eq => outside (Or.inl eq))
    rw [ih (fun mem => outside (Or.inr mem))]
    unfold Env.declare at step
    split at step
    · contradiction
    · cases step
      exact TopLevel.find_other _ ne _

theorem initOther (h : Init strict e bs f) (outside : q ∉ bs.map Prod.fst) :
    find q f.locals = find q e.locals := by
  induction h with
  | done => rfl
  | @more e k v u xs g now _ ih =>
    have ne : k ≠ q := fun eq => outside (List.mem_cons.mpr (Or.inl eq.symm))
    rw [ih (fun mem => outside (.tail _ mem))]
    have init := now.init
    unfold Env.initialize at init
    cases eq : find k e.locals with
    | none => rw [eq] at init;contradiction
    | some c =>
      obtain ⟨v,w⟩ := c
      rw [eq] at init
      cases v with
      | some => contradiction
      | none =>
        cases init
        exact TopLevel.find_other _ ne _

theorem noShadow {target : Object} (h : Block strict target bs e) (outside : q ∉ bs.map Prod.fst) :
    find q e.locals = none := by
  obtain ⟨_,decl,init⟩ := h.trace
  rw [initOther init outside,declareOther decl outside]
  rfl

def disjoint (ks : List Key) := variables.all fun k => decide (k ∉ ks)

structure Scope (strict : Bool) (bs : Bindings) (g : Env) : Prop where
  declared : ∃ e, Block strict {} bs e ∧ TemporalChain.Declare strict e variables g ∧
    g.locals = e.locals
  vars : Vars variables g

theorem each {α : Type} {xs : List α} {test : α → Bool}
    (ok : xs.all test) : ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil => intro x h;cases h
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro y mem
    cases mem with
    | head => exact first
    | tail _ m => exact ih rest _ m

theorem entryMem {α : Type} {x : Entry α} {xs : List (Entry α)}
    (h : x ∈ xs) : x.raw ∈ xs.map Entry.raw := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem scope (strict : Bool) (fresh : unique (bs.map Prod.fst))
    (sep : disjoint (bs.map Prod.fst)) : ∃ g, Scope strict bs g := by
  obtain ⟨e,initial⟩ := block strict {} fresh
  have ext : e.target.extensible := by rw [initial.targetKept]
  have ok : ∀ q ∈ variables, find q e.locals = none ∧ e.target.own q = none := by
    intro q mem
    refine ⟨noShadow initial (of_decide_eq_true (each sep q mem)),?_⟩
    rw [initial.targetKept];rfl
  obtain ⟨g,decl,vars,loc,_⟩ := TemporalChain.declare strict (by decide : unique variables) ext ok
  exact ⟨g,⟨e,initial,decl,loc⟩,vars⟩

theorem namesOf {pr : Program} {ds : List (Entry Amount)} {xs : List (Entry Start)}
    (d : ds.map Entry.raw = pr.durations) (x : xs.map Entry.raw = pr.dates)
    (opt i j : ObjectId) :
    (bindings pr.params opt i j ds xs).map Prod.fst = pr.lexical := by
  unfold bindings Program.lexical keys
  rw [← d,← x]
  simp only [List.map_append,List.map_map]
  rfl

end JsProof.Test262.TemporalBoundary
