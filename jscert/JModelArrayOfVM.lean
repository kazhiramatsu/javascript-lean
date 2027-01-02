import FlowLinear
import ObjectArrayOfLaws

/-!
Array.of receives an already evaluated list. Select the construction
route at the live heap, passing one numeric length to a constructor.
Individual definitions precede the separate final length assignment.
The machine preserves both the site and heap of every abrupt result.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects
open Objects.Iteration.ArrayOf (Ops End Site Started Writes Executes Defined)
open Flow.Linear (Code effect sequence)
abbrev V := Objects.Value
abbrev Answer (A : Type) := Site × Objects.Completion A

structure Methods (S : Type) where
  constructor : Heap S → V → Bool
  construct : V → List V → Code (Heap S) (Objects.Completion ObjectId)
  create : Nat → Code (Heap S) (Objects.Completion ObjectId)
  define : ObjectId → Nat → V → Code (Heap S) (Objects.Completion Unit)
  finish : ObjectId → Nat → Code (Heap S) (Objects.Completion Unit)

structure Models {S : Type} (m : Methods S) (ops : Ops S) : Prop where
  constructor : ∀ h c, m.constructor h c = ops.isConstructor h c
  construct : ∀ h c args, effect (m.construct c args) h = ops.construct h c args
  create : ∀ h n, effect (m.create n) h = ops.create h n
  define : ∀ h i k x, effect (m.define i k x) h = ops.define h i k x
  finish : ∀ h i n, effect (m.finish i n) h = ops.finish h i n

variable {S : Type} {h t : Heap S} {m : Methods S} {ops : Ops S}
  {i k : Nat} {xs : List V} {c : V} {out : End S}

def pack (out : End S) : Answer V × Heap S := ((out.site,out.status),out.heap)

theorem packed {r : Option (End S)} : r.map pack = some (pack out) ↔ r = some out := by
  cases r with
  | none => constructor <;> intro bad <;> cases bad
  | some e =>
    constructor
    · intro eq
      cases out
      cases e
      cases eq
      rfl
    · intro eq; cases eq; rfl

def gate (m : Methods S) (c : V) (n : Nat) : Code (Heap S) (Answer ObjectId) :=
  .read fun h =>
    if m.constructor h c then
      (m.construct c [Iteration.ArrayFrom.index n]).bind fun status =>
        .done (.construct,status)
    else (m.create n).bind fun status => .done (.create,status)

theorem gate_effect (ok : Models m ops) (h : Heap S) (c : V) (n : Nat) :
    effect (gate m c n) h =
      let p := Iteration.ArrayOf.route ops h c n
      p.2.map fun r => ((p.1,r.1),r.2) := by
  rw [gate,effect,ok.constructor,Iteration.ArrayOf.route]
  cases ops.isConstructor h c with
  | true =>
    rw [ite_eq_left rfl,sequence,ok.construct]
    cases ops.construct h c [Iteration.ArrayFrom.index n] <;> rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,sequence,ok.create]
    cases ops.create h n <;> rfl

theorem gate_iff (ok : Models m ops) {site : Site} {status : Objects.Completion ObjectId} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (gate m c k) h)
      (Flow.VM.start (.done (site,status)) t) ↔ Started ops h c k site (status,t) := by
  rw [Flow.Linear.trace_iff,gate_effect ok,← Iteration.ArrayOf.route_iff]
  cases Iteration.ArrayOf.route ops h c k with
  | mk tag result =>
    cases result with
    | none => constructor <;> intro bad <;> cases bad
    | some r =>
      cases r
      constructor <;> intro eq <;> cases eq <;> rfl

def write (m : Methods S) (i : ObjectId) : Nat → List V → Code (Heap S) (Answer V)
  | k,[] => (m.finish i k).bind fun
    | .normal _ => .done (.complete,.normal (.object i))
    | .typeError => .done (.length,.typeError)
    | .throwValue e => .done (.length,.throwValue e)
  | k,x::rest => (m.define i k x).bind fun
    | .normal _ => write m i (k+1) rest
    | .typeError => .done (.index k,.typeError)
    | .throwValue e => .done (.index k,.throwValue e)

theorem write_effect (ok : Models m ops) (i k : Nat) (h : Heap S) (xs : List V) :
    effect (write m i k xs) h = (Iteration.ArrayOf.write ops i h k xs).map pack := by
  induction xs generalizing h k with
  | nil =>
    rw [write,sequence,ok.finish,Iteration.ArrayOf.write]
    cases ops.finish h i k with
    | none => rfl
    | some r => obtain ⟨(_|_|_),_⟩ := r <;> rfl
  | cons x rest ih =>
    rw [write,sequence,ok.define,Iteration.ArrayOf.write]
    cases ops.define h i k x with
    | none => rfl
    | some r =>
      obtain ⟨status,t⟩ := r
      cases status with
      | normal _ => exact ih (k+1) t
      | _ => rfl

def invoke (m : Methods S) (c : V) (args : List V) : Code (Heap S) (Answer V) :=
  (gate m c args.length).bind fun
    | (_,.normal i) => write m i 0 args
    | (site,.typeError) => .done (site,.typeError)
    | (site,.throwValue e) => .done (site,.throwValue e)

theorem invoke_effect (ok : Models m ops) (c : V) (xs : List V) (h : Heap S) :
    effect (invoke m c xs) h = (Iteration.ArrayOf.run ops h c xs).map pack := by
  rw [invoke,sequence,gate_effect ok,Iteration.ArrayOf.run]
  cases Iteration.ArrayOf.route ops h c xs.length with
  | mk site result =>
    cases result with
    | none => rfl
    | some r =>
      obtain ⟨status,t⟩ := r
      cases status with
      | normal i => exact write_effect ok i 0 t xs
      | _ => rfl

def Run (m : Methods S) (h : Heap S) (c : V) (args : List V) (out : End S) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (invoke m c args) h)
    (Flow.VM.start (.done (out.site,out.status)) out.heap)

theorem run_iff (ok : Models m ops) : Run m h c xs out ↔ Executes ops h c xs out :=
  Flow.Linear.trace_iff.trans (by rw [invoke_effect ok]; exact packed.trans Iteration.ArrayOf.run_iff)

end JsProof.JSCert.Registered.ArrayOfVM
