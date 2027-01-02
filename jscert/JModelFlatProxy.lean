import JModelArraySource
import Test262ArrayFlatProxy

/-!
Proxy setup supplies both live links. A single flattening invocation
drives both logs. Comparing the get log evaluates its expected argument,
so the has log must be compared on the resulting heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatProxy
open Test262 ArraySegment
open Test262.ArrayFlatProxy
open IteratorCells (Memory)
variable {h z : Memory} {p : ArrayFlatProxy.Program}

def compareLog (i : Nat) (xs : ArrayFlat.Term) : Part Memory :=
  deliver (xs.one false) (fun h v t => xs.one false h = some (v,t)) (fun hit => hit)
    fun v => gate (fun t => ArrayFlat.compare t (.object i) v)
      (fun t => ArrayFlat.EqualElements t (.object i) v) (fun ok => ArrayFlat.compared ok) skip

theorem log_iff {i xs} : (compareLog i xs).seen h z ↔ Observed h i xs z := by
  constructor
  · rintro ⟨v,_,read,observed,rfl⟩; exact ⟨v,read,observed⟩
  · rintro ⟨v,read,observed⟩; exact ⟨v,z,read,observed,rfl⟩

def logs (p : ArrayFlatProxy.Program) : Part Memory :=
  gate (fun t => decide (t.extra.bad = false)) (fun t => t.extra.bad = false)
    (fun ok => of_decide_eq_true ok) <|
    thenNext (compareLog getLog p.gets) (compareLog hasLog p.checks)

def invoke (p : ArrayFlatProxy.Program) (links : Links) : Part Memory :=
  deliver (fun h => Objects.ArrayFlat.invoke links.ops 32 12 h p.task.request)
    (fun h c t => Objects.ArrayFlat.Executes links.ops 32 12 h p.task.request (c,t))
    (fun hit => Objects.ArrayFlat.invoke_iff.mp hit) fun
    | .normal _ => logs p
    | _ => update (fun _ => none) (fun _ _ => False) (fun h => nomatch h)

def program (p : ArrayFlatProxy.Program) : Part Memory :=
  deliver (fun _ => p.setup) (fun _ => p.Prepared) (fun hit => prepared hit) (invoke p)

theorem observations : (program p).seen ArrayFlatProxy.start z ↔ p.Completed z := by
  constructor
  · rintro ⟨links,entry,prep,c,t,ran,rest⟩
    cases c with
    | normal v =>
      obtain ⟨ok,u,left,right⟩ := rest
      exact ⟨links,entry,v,t,u,prep,ran,ok,log_iff.mp left,log_iff.mp right⟩
    | _ => exact False.elim rest
  · rintro ⟨links,entry,v,t,u,prep,ran,ok,left,right⟩
    exact ⟨links,entry,prep,.normal v,t,ran,ok,u,log_iff.mpr left,log_iff.mpr right⟩

theorem execution (p : ArrayFlatProxy.Program) : (program p).run ArrayFlatProxy.start = p.run := by
  change (p.setup.bind fun pair => (invoke p pair.1).run pair.2) = _
  unfold ArrayFlatProxy.Program.run
  cases p.setup with
  | none => rfl
  | some v =>
    obtain ⟨links,h⟩ := v
    dsimp only [Option.bind,bind,Bind.bind]
    change ((Objects.ArrayFlat.invoke links.ops 32 12 h p.task.request).bind _) = _
    cases Objects.ArrayFlat.invoke links.ops 32 12 h p.task.request with
    | none => rfl
    | some x =>
      obtain ⟨status,t⟩ := x
      cases status <;> rfl

theorem trace : Trace (program p) ArrayFlatProxy.start z ↔ p.run = some z := by
  rw [trace_iff,execution]

theorem replay (p : ArrayFlatProxy.Program) (ok : verify p = true) :
    Replay (some ArrayFlatProxy.start) (program p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some z =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys w lexAll parse mode src
      (fun p => ∃ z, (program p).seen ArrayFlatProxy.start z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => observations.symm

end JsProof.JSCert.Registered.FlatProxy
