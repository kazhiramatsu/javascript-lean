import Test262TemporalDurationReuseBlock

/-!
Hoist each lexical name before the first allocation, initialize the shared records and run all groups. Every argument remains bound at program end.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationReuse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalRelations (Bound Declare Initialized Pending)
open TopLevel (Env)
open TemporalFieldCopy (Bag Stored Collected Changed Receiver Home build order realm site change)

structure Program where
  family : Family
  defs : List Definition
  blocks : List Block
  deriving Lean.ToExpr

def Program.keys (p : Program) := labels p.defs ++ names p.blocks

def safe (d : Definition) := d.fields.all fun a => a.2.safe

def check (p : Program) :=
  p.family == .duration && TemporalDay.unique p.keys && !p.blocks.isEmpty &&
    p.defs.all safe && p.blocks.all (checkBlock p.defs p.family)

structure Executed (strict : Bool) (p : Program) (g : Object) (w z : World S) : Prop where
  literals : ∀ d, d ∈ p.defs → ∀ a, a ∈ d.fields → a.2.Exact
  run : ∃ a e f t, Declare (.script strict) false ⟨g,[]⟩ p.keys a ∧
    Install strict a w p.defs e t ∧ Blocks strict p.family e t p.blocks f z ∧
    Available f z p.defs ∧ f.target = g
  frame : w.extendsHeap z

variable {p : Program} {strict : Bool}

theorem exactDefs {ds} (ok : List.all ds safe = true) :
    ∀ d, d ∈ ds → ∀ a, a ∈ d.fields → a.2.Exact := by
  induction ds with
  | nil => exact fun _ h => nomatch h
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro q mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rintro ⟨k,v⟩ m
      exact TemporalFieldCopy.exactEntry ok.1 m
    · exact ih ok.2 q tail

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {w : World S} (g : Object), Home p.family w → ∃ z, Executed strict p g w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S w g live
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,uniq⟩,_⟩,safeDefs⟩,tests⟩ := ok
  obtain ⟨a,decl,pending,_,old⟩ := TemporalRelations.declare (e := ⟨g,[]⟩)
    (.script strict) false uniq (fun _ _ => rfl)
  obtain ⟨e,t,init,table,_,rest,same,wt⟩ := install (ds := p.defs) (ks := names p.blocks) strict w pending
  obtain ⟨f,z,ran,keep,eq,tz⟩ := blocks strict (live.more wt) table rest tests
  exact ⟨_,⟨exactDefs safeDefs,⟨_,_,_,_,decl,init,ran,table.more keep tz,
    eq.trans (same.trans old)⟩,World.append wt tz⟩⟩

theorem realized (ok : Verified strict p) :
    ∃ z, Executed strict p {} (TemporalFieldCopy.world p.family) z :=
  ok _ (TemporalFieldCopy.home _)

end JsProof.Test262.TemporalDurationReuse
