import Test262TemporalDayEdgeRun

/-!
Tie repeated assignments, a lexical constant and two-step BigInt aliasing to their distinct evaluation orders. Round arguments in the saved-expression variant are created after the receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}
open IntrinsicOwn (HasSlot)
open TemporalBuiltin (ValueSlot)
open ISO.Bounds (zoneNS)
open TemporalRoundGuard (Trace trace Argument)
open TemporalInvalid (caught)
variable {e : Env} {strict : Bool}

def check : Program → Bool
  | ⟨.repeated,opts,rows⟩ => checkRows ⟨.repeated,opts,rows⟩
  | ⟨.constant,none,[q]⟩ => checkRow none q
  | ⟨.saved,some b,[q]⟩ => b.supplied && checkRow (some b) q
  | _ => false

def Start (s : Bool) (g : Object) : Prop :=
  (TopLevel.Env.mk g []).declare (.script s) zdt .variable = some (update g .undef) ∧
  (update g .undef).read (.script s) zdt = some .undef

theorem start (s : Bool) (g : Object) (fresh : g.own zdt = none) (ext : g.extensible = true) :
    Start s g :=
  ⟨TopLevel.declare_script rfl fresh ext s, TopLevel.read_script rfl s .undef⟩

theorem frame {s : Bool} {g : Object} {prev : V} {rows : List Row}
    (run : Steps s e opts j g prev w rows z) (global : Object) (old : V) :
    Steps s e opts j global old w rows z := by
  induction run generalizing global old with
  | stop => exact .stop
  | step built _ passed _ ih =>
    exact .step built (written _ _ _ _) passed (ih _ _)

inductive Executed (s : Bool) (e : Env) (w : World S) : Program → World S → Prop where
  | repeated {o} {rows : List Row} {pre id last} :
      rows.isEmpty = false → Prepared e o w id pre → DeclaredOptions s o id →
      (∀ g : Object, g.own zdt = none → g.extensible = true →
        Start s g ∧ Steps s e o id g .undef pre rows last) →
      Executed s e w ⟨.repeated,o,rows⟩ last
  | constant {row localTime id t last} :
      Constructed s e w row localTime id t → TemporalBuiltin.Bound s "z" id →
      Assertion e t id 0 row localTime none last →
      Executed s e w ⟨.constant,none,[row]⟩ last
  | saved {row : Row} {localTime id t last bag oid mid} :
      Saved s row.receiver id → Constructed s e w row localTime id t →
      Prepared e (some bag) t oid mid → DeclaredOptions s (some bag) oid →
      Assertion e mid id oid row localTime (some bag) last →
      Executed s e w ⟨.saved,some bag,[row]⟩ last

def Verified (s : Bool) (g : Program) :=
  ∀ {S : Type} {e} {w : World S}, Home e w → ∃ z, Executed s e w g z ∧ w.extendsHeap z

theorem verified {g : Program} (ok : check g = true) (s : Bool) : Verified s g := by
  intro S e w h
  obtain ⟨binding,o,rows⟩ := g
  cases binding with
  | repeated =>
    rw [check] at ok
    rw [checkRows,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨id,t,built,live,inc⟩ := prepare h ok.1.2
    obtain ⟨z,run,ext⟩ := steps s (h.more inc) live ok.2 {} .undef
    refine ⟨z,.repeated ok.1.1 built (fun _ _ => declared _ _ _) (fun g f h =>
      ⟨start s g f h,frame run g _⟩),World.append inc ext⟩
  | constant =>
    cases o with
    | some => cases ok
    | none =>
      cases rows with
      | nil => cases ok
      | cons row rem =>
        cases rem with
        | cons => cases ok
        | nil =>
          obtain ⟨p,i,t,built,held,inc,done⟩ :=
            construct (opts := none) (q := row) s h ok
          obtain ⟨z,passed,ext⟩ := runAssertion (j := 0) (opts := none) (h.more inc) True.intro held done
          exact ⟨z,.constant built (TemporalBuiltin.bound _ _ _) passed,World.append inc ext⟩
  | saved =>
    cases o with
    | none => cases ok
    | some b =>
      cases rows with
      | nil => cases ok
      | cons row rem =>
        cases rem with
        | cons => cases ok
        | nil =>
          rw [check,Bool.and_eq_true] at ok
          obtain ⟨p,i,t,built,held,inc,done⟩ := construct s h ok.2
          obtain ⟨j,u,bag,live,grow⟩ := prepare (opts := some b) (h.more inc) ok.1
          have ext := World.append inc grow
          obtain ⟨z,passed,out⟩ := runAssertion (h.more ext) live (held.more grow) done
          exact ⟨z,.saved (saved _ _ _) built bag (fun _ _ => declared _ _ _) passed,
            World.append ext out⟩

end JsProof.Test262.TemporalDayEdge
