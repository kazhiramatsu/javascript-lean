import Test262IntlRoundInputRead
import Test262IntlRoundInputNumber
import Test262IntlDecimalRoundRun
import ObjectArrayLiteralIterator
import ObjectArrayDenseTrace

/-!
The spread case evaluates the Number property name before converting it to a
string. The named option table is shared by two calls. Each mode is joined
to the checked arithmetic and locale-conditional comparison of the helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundInput
open Values Objects


open ArrayCallback (Executes)
open ArrayCallback.Dense (ops request buffer events)
open Iteration.Indexed (Collected plain)
open IntlDecimalRound (Suite Proven)

def Group.inputs (g : Group) : Bool :=
  match g.via with
  | .own => true
  | .number => g.suite.rows.all fun kv => converted false kv.1
  | .spread => g.suite.rows.all fun kv => converted true kv.1

def Group.check (g : Group) := g.inputs && g.suite.verify

def verify (p : Program) :=
  !p.groups.isEmpty && decide (p.groups.length ≤ Arrays.maxLength) && p.groups.all Group.check

structure PassedGroup (g : Group) : Prop where
  format : ∃ s, Proven g.suite s
  number : g.via = .number → ∀ kv ∈ g.suite.rows, Stable false kv.1
  property : g.via = .spread → ∀ kv ∈ g.suite.rows, Stable true kv.1

theorem checked {g : Group} (ok : g.check = true) : PassedGroup g := by
  obtain ⟨inputs,format⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨IntlDecimalRound.proven format,?_,?_⟩
  · intro num pair inside
    rw [Group.inputs,num] at inputs
    exact stable ((Values.checked_all (fun kv => converted false kv.1) g.suite.rows).mp inputs pair inside)
  · intro num pair inside
    rw [Group.inputs,num] at inputs
    exact stable ((Values.checked_all (fun kv => converted true kv.1) g.suite.rows).mp inputs pair inside)

def calls (p : Program) : IntlDecimalRound.Program := ⟨p.order,p.groups.map Group.suite⟩

def Spread : Prop :=
  ∀ (h : Heap Unit) (a : ObjectId) (options data : Objects.Value),
    h.node a = some (ArrayJoin.Dense.array id [options,data]) →
    ∃ z, Collected (plain ⟨0,1⟩) (Iteration.Indexed.start h a .value) [options,data] z ∧
      z.heap.node a = some (ArrayJoin.Dense.array id [options,data]) ∧ z.cursor.source = none

def Each (p : Program) : Prop :=
  ∀ (h : Heap Unit) (a fn : ObjectId) (assign : Group → Objects.Value) (call : Calls Unit),
    h.node a = some (buffer none (p.groups.map assign)) →
    Executes (ops call fn (fun _ => true)) h (request a fn)
      ⟨.normal .undef,h,events a fn 0 (p.groups.map assign)⟩

structure Passed (p : Program) : Prop where
  helper : IntlDecimalRound.Passed (calls p)
  inputs : ∀ g ∈ p.groups, PassedGroup g
  spread : Spread
  schedule : Each p

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  have all : ∀ g ∈ p.groups, PassedGroup g := fun g inside => checked (ok.2 g inside)
  have helper : IntlDecimalRound.verify (calls p) = true := by
    rw [IntlDecimalRound.verify,calls,Bool.and_eq_true,Values.checked_all]
    constructor
    · simpa only [List.isEmpty_map] using ok.1.1
    · intro x inside
      have lift {gs : List Group} (hit : x ∈ gs.map Group.suite)
          (each : ∀ g ∈ gs, g.check = true) : x.verify = true := by
        induction gs with
        | nil => cases hit
        | cons g gs ih =>
          cases hit with
          | head => exact (Bool.and_eq_true_iff.mp (each _ (.head _))).2
          | tail _ tail => exact ih tail (fun _ mem => each _ (.tail _ mem))
      exact lift inside ok.2
  refine ⟨IntlDecimalRound.verified helper,all,?_,?_⟩
  · intro h a opts data hit
    exact Iteration.Indexed.Literal.dense _ hit (show 2 ≤ Arrays.maxLength by decide)
  · intro h a fn assign call hit
    exact ArrayCallback.Dense.executes call fn hit (by rw [List.length_map]; exact ok.1.2)
      ((Values.checked_all ..).mpr fun _ _ => rfl)

end JsProof.Test262.IntlRoundInput
