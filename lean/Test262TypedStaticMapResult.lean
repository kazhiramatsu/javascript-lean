import Test262TypedStaticMapMachine

/-!
Every assertion is evaluated against the very array filled by the
mapper. Fields of the argument records are obtained with ordinary Get.
The proof checks receiver identity, arity, values, indices and order
even when the source observes only one of them.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open TypedCtorProto.Read (ending)
open TypedArrays.Static (Context Ops Runs run End Compatible)
open TypedArrays.Species (number)
open TypedStaticValues (State Memory Source Batch mapId Supported allocated Views)
open TypedStaticGate (ordinary)
open TypedArrayStates (targetId target)
open Assign (lengthKey indexKey)
open Iteration.Indexed (read)

abbrev Gets (h : Memory) (id : ObjectId) (k : Key) (v : V) :=
  ∀ fn : Calls State, Get fn h id k (.object id) h.nodes.length (.normal v,h)

def check (h : Memory) (i : Nat) : Report → Bool
  | .receiver r => decide (read h resultId (indexKey i) = some r.value)
  | .parameters x k n =>
    match read h resultId (indexKey i) with
    | some (.object o) =>
      decide (read h o (key "kValue") = some (.primitive x) ∧
        read h o (key "k") = some (number k) ∧
        read h o (key "argsLength") = some (number n))
    | _ => false

def Observed (h : Memory) (i : Nat) : Report → Prop
  | .receiver r => Gets h resultId (indexKey i) r.value
  | .parameters x k n =>
    ∃ id, Gets h resultId (indexKey i) (.object id) ∧
      Gets h id (key "kValue") (.primitive x) ∧
      Gets h id (key "k") (number k) ∧ Gets h id (key "argsLength") (number n)

def checks (h : Memory) : Nat → List Report → Bool
  | _,[] => true
  | k,r::rs => check h k r && checks h (k+1) rs

inductive Observations (h : Memory) : Nat → List Report → Prop where
  | endOf : Observations h k []
  | item : Observed h k r → Observations h (k+1) rs → Observations h k (r::rs)

variable {h : Memory} {i : Nat}

theorem observed {r : Report} (ok : check h i r = true) : Observed h i r := by
  cases r with
  | receiver x => exact Iteration.Indexed.get_data (of_decide_eq_true ok)
  | parameters x k n =>
    rw [check] at ok
    cases hit : read h resultId (indexKey i) with
    | none => rw [hit] at ok;cases ok
    | some item =>
      rw [hit] at ok
      cases item with
      | object o =>
        obtain ⟨v,idx,len⟩ := of_decide_eq_true ok
        exact ⟨o,Iteration.Indexed.get_data hit,Iteration.Indexed.get_data v,
          Iteration.Indexed.get_data idx,Iteration.Indexed.get_data len⟩
      | _ => cases ok

theorem observations {rs : List Report} (ok : checks h i rs = true) :
    Observations h i rs := by
  induction rs generalizing i with
  | nil => exact .endOf
  | cons _ _ ih =>
    rw [checks,Bool.and_eq_true] at ok
    exact .item (observed ok.1) (ih ok.2)

def frames (self : V) : List (Option V) → Nat → List (V × List V)
  | [],_ => []
  | x::xs,i => (self,[x.getD .undef,number i])::frames self xs (i+1)

def Program.bound (p : Program) (s : Bool) : V :=
  if p.object then .object thisId else if s then .undef else .object globalId

abbrev Correct (p : Program) (s : Bool) (z : End State) : Prop :=
  z.heap.extra.made = true ∧ z.heap.extra.bad = false ∧ z.status = .normal target ∧
  z.phase = .result ∧ z.heap.extra.raw.length = p.slots.length ∧
  z.heap.extra.mapped = frames (p.bound s) p.slots 0 ∧
  read z.heap resultId lengthKey = some (number p.expected.length)

def column (p : Program) (z : End State) (e : Element) :=
  decide (TypedArrayWrite.isBig e = p.base.g.big) &&
  match TypedColumn.normalize e z.heap.extra.raw with
  | some xs => TypedStaticValues.valid z.heap.extra.raw xs e
  | _ => false

structure Verified (p : Program) (s : Bool) (z : End State) (e : Element) : Prop where
  resolved : Lookup p s
  execute : Runs p.context (ops p s e) (initial p) .start z
  completed : Correct p s z
  support : Supported p.base z.heap e
  allocated : TypedStaticValues.allocated p.base z.heap e
  physical : ∃ xs, Views p.base z.heap e xs
  count : Gets z.heap resultId lengthKey (number p.expected.length)
  results : Observations z.heap 0 p.expected

def evaluate (p : Program) (s : Bool) :=
  run p.context (ops p s (TypedStaticValues.reference p.base)) 60 (initial p) .start

def verifyMode (s : Bool) (p : Program) :=
  decide (p.slots.length ≤ 6) &&
  match evaluate p s with
  | none => false
  | some z =>
    decide (Correct p s z) && checks z.heap 0 p.expected &&
    (p.family.elements true).all (column p z)

def Passed (p : Program) (s : Bool) :=
  ∃ z, ∀ half, Visits (Verified p s z) (p.family.elements half)

theorem verified {s : Bool} {p : Program} (ok : verifyMode s p = true) : Passed p s := by
  rw [verifyMode,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨bound,ok⟩ := ok
  cases ran : evaluate p s with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨part,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨check,results⟩ := Bool.and_eq_true_iff.mp part
    have completed : Correct p s z := of_decide_eq_true check
    refine ⟨z,fun half => TypedArrayFamily.visits_iff.mpr ?_⟩
    intro e seen
    have admitted := (Family.admitted p.family e true).mpr
      ⟨((Family.admitted p.family e half).mp seen).1,.inl rfl⟩
    have each := (Values.checked_all _ _).mp all e admitted
    rw [column,Bool.and_eq_true,decide_eq_true_eq] at each
    have support : Supported p.base z.heap e :=
      ⟨completed.1,Nat.le_trans bound (by decide),each.1⟩
    have first := TypedArrays.Static.sound (ctx:=p.context)
      (ops:=ops p s (TypedStaticValues.reference p.base)) (n:=60) (h:=initial p) (p:=.start) ran
    refine ⟨lookup p s,(compatible (p:=p) support.bound _ _).transport first,completed,
      support,support.allocated,?_,Iteration.Indexed.get_data completed.2.2.2.2.2.2,observations results⟩
    have ready := each.2
    cases norm : TypedColumn.normalize e z.heap.extra.raw with
    | none => rw [norm] at ready;cases ready
    | some xs =>
      rw [norm] at ready
      exact ⟨xs,TypedStaticValues.views support completed.2.2.2.2.1 ready⟩
end JsProof.Test262.TypedStaticMap
