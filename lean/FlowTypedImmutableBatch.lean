import FlowTypedImmutableChecks

/-! Visit the outer mask loop and its inner edit loop for either
Reflect availability. Temporary descriptor objects live in private
heaps. The same byte block backs every visit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Objects.TypedArrays.Immutable (World)
open Objects.TypedArrays (Element Witness)
open TypedImmutableDefine (copies changes failures denied unchanged Complete)
open TypedImmutableGate (full)
open Flow (Runs)
variable {le : Bool} {e : Element} {w z : World} {kinds : Witness}
  {p : TypedImmutableDefine.Program}
open Flow.Linear (isolate isolate_iff require require_iff)
open Flow.Series (compile)

def each (lock : Protection) (a : Snapshot) (b : Bool) (alt : Text)
    (reflect bad : Bool) (m : Mask) (d : Change) : Code Unit Unit :=
  let hooks : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ _ => false⟩
  let args : Heap Unit := ⟨[bag m d b alt],()⟩
  let run := action lock (fun _ _ => none) (fromView a) hooks 0 b
  (isolate (fromHeap a args) (compile run (order reflect bad))).bind fun _ => .done ()

theorem each_run (ok : Check lock a m d b alt reflect bad) :
    Runs machine (each lock a b alt reflect bad m d) () () () := by
  let hooks : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ _ => false⟩
  let args : Heap Unit := ⟨[bag m d b alt],()⟩
  have trace := ordered hooks (fun _ _ => none)
    (h := args) (i := 0) rfl ok.1 ok.2
  exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp trace,rfl⟩,.done⟩

theorem loop {C : Type} {step : C → Code Unit Unit} {xs : List C}
    (ok : ∀ x ∈ xs, Runs machine (step x) () () ()) :
    Runs machine (compile step xs) () () () := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    exact Flow.Series.cons.mpr ⟨(),ok x (.head _),ih fun y mem => ok y (.tail _ mem)⟩

def row (lock : Protection) (a : Snapshot) (b : Bool) (alt : Text)
    (reflect : Bool) (m : Mask) : Code Unit Unit :=
  (each lock a b alt reflect false m unchanged).bind fun _ =>
    compile (each lock a b alt reflect true m) (denied m)

def batch (lock : Protection) (a : Snapshot) (b : Bool) (alt : Text) (reflect : Bool) :
    Code Unit Unit :=
  let h : Heap Unit := ⟨[],()⟩
  (ImmutableProbe.own lock a h (indexKey 0)).bind fun first =>
    require (first = some (frozen (zero b))) (compile (row lock a b alt reflect) copies)

theorem batch_run (ok : Checks lock a b alt) (reflect : Bool) :
    Runs machine (batch lock a b alt reflect) () () () := by
  refine Runs.bind_iff.mpr ⟨_,_, Flow.VM.execution_iff.mp (ok.initial Unit ⟨[],()⟩),
    require_iff.mpr ⟨rfl,loop ?_⟩⟩
  intro m mem
  exact Runs.bind_iff.mpr ⟨(),(),each_run (ok.copied reflect m mem),
    loop fun d changed => each_run (ok.rejected reflect m mem d changed).2.2⟩

end JsProof.Test262.ImmutableDefineFlow
