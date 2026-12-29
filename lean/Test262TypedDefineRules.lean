import Test262TypedDefineKeys
import Test262TypedGetterObserve
import Test262TypedJoinGrowthMemory

/-!
Decompose each successful execution into ordered transitions. Reflect's
false result is an ordinary rejection, retaining the exact pre-definition
heap. A helper trial may instead modify that heap for the next action.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

open TypedRange (Sequence sequence)
open Objects.Properties (Applies)
open TypedGetter (Returned)

variable {a : EnvironmentView} {h t : Frame}

theorem defined {n : Name} {attr : Attr} {b : Bool}
    (ok : step a h (.define n attr b) = some t) :
    ∃ d u, Objects.Properties.toDescriptor hooks
      (h.heap.setNode 4 (attr.object a.big)) 2 (.object 4) = some (.normal d,u) ∧
      Applies .reflect u 1 (n.ref a.dynamic) d (.normal (flag b),t.heap) ∧
      (b = false → t.heap = u) := by
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,z⟩,applied,good⟩ := Assign.bind_some_iff.mp tail
  cases v with
  | normal x =>
    cases x with
    | primitive d =>
      cases d with
      | flag ans =>
        by_cases same : ans = b
        · subst ans
          simp only [guard] at good
          cases good
          obtain ⟨w,u,converted,used⟩ := converted (h:=h.heap) (k:=n.ref a.dynamic)
            (a:=attr) (big:=a.big) (yes:=b) applied
          exact ⟨w,u,converted,used,fun no =>
            (Objects.Properties.reflect_rejection (by rw [no] at used;exact used)).1⟩
        · simp only [guard,ite_eq_right same] at good
          cases good
      | _ => cases good
    | _ => cases good
  | _ => cases good

theorem probed {n : Name} {p : Probe}
    (ok : step a h (.check n p) = some t) :
    DescriptorScripts.inspectProbe p h.heap receiver (EnvValue (n.ref a.dynamic)) .undef none =
      some t.heap := by
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,checked,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  exact checked

theorem requires_fixed (ok : step a h .close = some t) :
    a.style.onlyFixed = true ∧
    ∃ o, h.heap.node 1 = some o ∧ t.heap = h.heap.setNode 1 (Integrity.close o) := by
  obtain ⟨o,found,tail⟩ := Assign.bind_some_iff.mp ok
  cases fixed : a.style.onlyFixed with
  | false => rw [fixed] at tail;cases tail
  | true => rw [fixed] at tail;cases tail;exact ⟨rfl,o,found,rfl⟩

inductive Steps (a : EnvironmentView) : Frame → List Action → Frame → Prop
  | nil : Steps a beginState [] beginState
  | next : step a first action = some mid → Steps a mid actions last →
      Steps a first (action::actions) last

theorem steps_iff {xs : List Action} : run a h xs = some t ↔ Steps a h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      obtain ⟨_,one,more⟩ := Assign.bind_some_iff.mp ok
      exact .next one (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | next one _ ih => exact Assign.bind_some_iff.mpr ⟨_,one,ih⟩

def label (d : Datum) := Descriptor.fresh (.primitive d)

def Visible (m : Memory) (xs : List Datum) :=
  ∃ o, m.node 1 = some o ∧ ∀ i, i ≤ 2 →
    o.own (Assign.indexKey i) = (ByteConversions.atIndex xs i).map label

def preserves (k : Family) (s : Style) (q : Key) :=
  let cells := (source k s).cells
  match run ⟨s,k,q⟩ (start k s) s.steps with
  | none => false
  | some t => match t.heap.node 1 with
    | none => false
    | some o => [0,1,2].all fun i => decide
        (o.own (Assign.indexKey i) = (ByteConversions.atIndex cells i).map label)

theorem prepared {k : Family} {s : Style} {q : Key}
    (ok : preserves k s q = true) :
    ∃ t, Steps ⟨s,k,q⟩ (start k s) s.steps t ∧ Visible t.heap (source k s).cells := by
  unfold preserves at ok
  cases eq : run ⟨s,k,q⟩ (start k s) s.steps with
  | none => rw [eq] at ok;cases ok
  | some t =>
    rw [eq] at ok
    cases target : t.heap.node 1 with
    | none => dsimp only at ok;rw [target] at ok;cases ok
    | some o =>
      dsimp only at ok
      rw [target] at ok
      refine ⟨t,steps_iff.mp eq,o,target,fun i le => ?_⟩
      have all := (checked_all (fun j => decide
        (o.own (Assign.indexKey j) = (ByteConversions.atIndex (source k s).cells j).map label)) [0,1,2]).mp ok
      apply of_decide_eq_true
      apply all i
      cases i with
      | zero => exact .head _
      | succ i =>
        cases i with
        | zero => exact .tail _ (.head _)
        | succ i =>
          cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ le))
          exact .tail _ (.tail _ (.head _))
end JsProof.Test262.TypedDefine
