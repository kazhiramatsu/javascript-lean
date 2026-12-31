import Test262SmTypedFixed
import Test262TypedCtorNewProjection

/-!
Project the concrete Int32Array and its ordinary prototype path to the two named keys. Only strings classified as ordinary by CanonicalNumericIndexString can take this write route. A failed strict assignment leaves the same closed receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

inductive Field where
  | absent | mutable | sealed | frozen
  deriving DecidableEq, Lean.ToExpr

structure Phase where
  locked : Bool
  field : Field
  deriving DecidableEq, Lean.ToExpr

def item := str "test"
def added : Descriptor := .fresh item

def encoded (f : Field) : Option Descriptor := match f with
  | .absent => none
  | .mutable => some added
  | .sealed => some (Integrity.restrict .sealed added)
  | .frozen => some (Integrity.restrict .frozen added)

def obj (s : Phase) : Objects.Object :=
  let o := {fresh .int32 with extensible := !s.locked}
  match encoded s.field with | none => o | some d => o.put (key "b") d

def store (s : Phase) := (view .int32).setNode targetId (obj s)
def start : Phase := ⟨false,.absent⟩
def extra : Phase := ⟨false,.mutable⟩
def stop (s : Phase) : Phase := {s with locked := true}
def finalFor (l : Level) : Phase := ⟨true,match l with
  | .sealed => .sealed | .frozen => .frozen⟩

theorem node (s : Phase) : (store s).node targetId = some (obj s) :=
  Heap.node_setNode (nodes .int32).1 _

theorem initial : store start = view .int32 := by rfl

theorem kept (s : Phase) : (obj s).own (key "b") = encoded s.field ∧
    (obj s).own (key "c") = none ∧ (obj s).extensible = !s.locked := by
  cases s with
  | mk locked field => cases field <;> exact ⟨rfl,rfl,rfl⟩

theorem changed_node (s t : Phase) : (store s).setNode targetId (obj t) = store t := by
  unfold store Heap.setNode
  dsimp only
  rw [List.set_set]

theorem closed_node (s : Phase) : (store s).setNode targetId (close (obj s)) = store (stop s) := by
  have eq : close (obj s) = obj (stop s) := by
    cases s with | mk locked field => cases field <;> rfl
  rw [eq,changed_node]

def write (s : Phase) (k : Key) (v : V) : Option (Outcome Unit V) := do
  let .ordinary ← TypedArrayIndex.route k | none
  Objects.strictSet deny (store s) targetId k v (.object targetId) 4

theorem b_ordinary : TypedArrayIndex.route (key "b") = some .ordinary := by rfl
theorem c_ordinary : TypedArrayIndex.route (key "c") = some .ordinary := by rfl

theorem enters : write start (key "b") item = some (.normal item,store extra) := by
  rw [write,b_ordinary]
  rfl

theorem no_new (f : Field) : write ⟨true,f⟩ (key "c") (num 15) =
    some (.typeError,store ⟨true,f⟩) := by
  rw [write,c_ordinary]
  cases f <;> rfl

theorem patched (a : Snapshot) (id : a.record.id = targetId) (l : Level) :
    (ops a backing).define (store (stop extra)) targetId (key "b") (Integrity.patch l added) =
      some (.normal true,store (finalFor l)) := by
  dsimp only [ops]
  rw [id,ite_eq_left (show (targetId == targetId) = true from Nat.beq_refl _)]
  change SmTypedFixed.define a _ _ _ = _
  rw [SmTypedFixed.define,b_ordinary]
  dsimp only [Option.bind,Bind.bind]
  rw [id]
  cases l <;> rfl

end JsProof.Test262.SmTypedSeal
