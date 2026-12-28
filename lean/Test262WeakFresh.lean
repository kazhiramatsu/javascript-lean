import Test262WeakFreshVacancy

/-!
Bind both empty enumeration traces and the no-cleanup invariant to
the actual ordered statements and both effective Script goals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open ObjectBox (World)
open CompoundAccess (plain)

def preludeOf (p : Program) : List WeakLife.Command :=
  [.assign false p.arg (.plain p.input.operand),
   .assign false p.owner (.construct p.input.brand true (.leaf (.localVar p.arg)))] ++ p.before

def run (p : Program) : Option Unit := do
  let (fs,s) ← WeakLife.frames initial (preludeOf p)
  let t ← loop s p.owner false
  let u ← loop t p.owner true
  let (gs,_) ← WeakLife.frames u p.after
  guard ((fs ++ gs).all unused)
  guard (Weak.check {} (fs ++ gs))

def Program.both (p : Program) := (run p).isSome

def Passed (p : Program) :=
  ∃ fs s t u gs z, WeakLife.Plans initial (preludeOf p) fs s ∧
    NoVisits s p.owner false t ∧ NoVisits t p.owner true u ∧ WeakLife.Plans u p.after gs z ∧
    Uncalled {} (fs ++ gs) ∧ Weak.Guaranteed (fs ++ gs)

theorem checked {p} (ok : run p = some ()) : Passed p := by
  obtain ⟨⟨_,_⟩,first,more⟩ := unpack ok
  obtain ⟨_,names,more⟩ := unpack more
  obtain ⟨_,symbols,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,last,more⟩ := unpack more
  obtain ⟨_,quiet,valid⟩ := unpack more
  exact ⟨_,_,_,_,_,_,WeakLife.compiled first,no_visits names,no_visits symbols,
    WeakLife.compiled last,uncalled start_vacant (guarded quiet),Weak.guaranteed_iff.mp (guarded valid)⟩

theorem check {p : Program} (ok : p.both = true) : Passed p := by
  cases hit : run p with
  | none => rw [Program.both,hit] at ok;cases ok
  | some => exact checked hit

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check checked⟩
end JsProof.Test262.WeakFresh
