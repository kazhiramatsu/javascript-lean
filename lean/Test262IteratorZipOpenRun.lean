import Test262IteratorZipOpenCalls

/-!
Collect successful inner records only after GetIteratorFlattenable.
A failed outer step omits the outer iterator from cleanup. An inner
acquisition failure closes all preceding records before the outer one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto answer log stuck)
open IteratorDraft (ctor arrayProto valuesId)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def acquire (site : Site) (keyed : Bool) (cfg : Zip.Config) (h : Memory) :
    Option (Outcome (Helper.Cell State) (List Zip.Lane)) := do
  let b := site.builder
  if keyed then
    let out ← Zip.keyedLanes (hooks b) (access b site.trap) symbol cfg h
    return Outcome.map Prod.snd out
  else Zip.arrayLanes (hooks b) symbol 5 cfg h

def evaluate (site : Site) (keyed : Bool) : Option Answer := do
  let b := site.builder
  let opt ← Zip.configure (hooks b) b.heap (.object site.source) site.options
  let opened ← opt.bind (acquire site keyed)
  opened.bind fun _ h => do
    let (id,t) := h.allocate {prototype := some helperProto}
    return (.normal (.object id),t)

def execute (xs : List Subject) (p : Probe) : Option Answer := do
  let h ← subjects xs initial
  let site ← setup ⟨h,[]⟩ p.input
  evaluate site p.input.isKeyed

def agreed (p : Probe) (out : Answer) : Bool :=
  !(data out.2).invalid && decide ((data out.2).log.reverse = p.trace) &&
    IteratorZip.accepts (p.expected.elim .effect IteratorZip.Expected.throws) out

def check (xs : List Subject) (probe : Probe) := (execute xs probe).any (agreed probe)

structure Observed (xs : List Subject) (probe : Probe) : Prop where
  static : IteratorDraft.Installed (IteratorZip.method probe.input.isKeyed)
  observed : ∃ h site out,
    subjects xs initial = some h ∧ setup ⟨h,[]⟩ probe.input = some site ∧
    evaluate site probe.input.isKeyed = some out ∧
    (data out.2).invalid = false ∧ (data out.2).log.reverse = probe.trace ∧
    IteratorZip.accepts (probe.expected.elim .effect IteratorZip.Expected.throws) out = true

theorem observed {xs p} (ok : check xs p = true) : Observed xs p := by
  rw [check] at ok
  cases eq : execute xs p with
  | none => rw [eq] at ok; cases ok
  | some out =>
    rw [eq] at ok
    change agreed p out = true at ok
    rw [agreed,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨h,a,b⟩ := unpack eq
    obtain ⟨site,b,c⟩ := unpack b
    have safe : (data out.2).invalid = false := by
      have neg := ok.1.1
      cases yes : (data out.2).invalid <;> first | rfl | rw [yes] at neg; cases neg
    exact ⟨IteratorDraft.installed _,h,site,out,a,b,c,safe,of_decide_eq_true ok.1.2,ok.2⟩

theorem inner_failed {S : Type} {ops : Hooks S} {sym outer h v t err s records out}
    (next : Moved ops true outer h (.item v,t))
    (bad : Flattened ops t sym v (Zip.abrupt err,s))
    (done : Zip.Unwound ops s (Zip.abrupt err) (outer::records) out) :
    Zip.Collected ops sym outer records h 1 out ∧ out.1 = Zip.abrupt err ∧
    ∃ u, Zip.Unwound (A := List Record) ops s (Zip.abrupt err) records (Zip.abrupt err,u) ∧
      Assignment.Closing.Closed ops u outer.iterator (Zip.abrupt err) out := by
  refine ⟨.refused next bad done,done.saved,?_⟩
  cases done with
  | cons later last =>
    have eq := later.saved
    dsimp only at eq
    cases eq
    exact ⟨_,later,last⟩

theorem step_failed {S : Type} {ops : Hooks S} {sym outer h loc err s records out}
    (next : Moved ops true outer h (.failed loc err,s))
    (done : Zip.Unwound ops s (Zip.abrupt err) records out) :
    Zip.Collected ops sym outer records h 1 out ∧ out.1 = Zip.abrupt err :=
  ⟨.stopped next done,done.saved⟩

end JsProof.Test262.IteratorZipOpen
