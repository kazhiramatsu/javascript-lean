import FlowGlobalTopBinding
import FlowTryDeleteBinding

/-!
A non-reference delete consumes no property hooks. Deleting x after
a sloppy write distinguishes the configurable implicit property from
a non-configurable var. Compare the observed Number and retain the
stronger source-level equality of the original decimal numerals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

def self (strict : Bool) : Code Store Bool :=
  (Flow.Plan.done (global strict)).bind fun _ => .done true

theorem self_iff {b : Bool} (hooks : Objects.Deletion.Hooks Unit Unit) :
    Trace (self strict) h b t ↔ Objects.Deletion.Applied hooks strict h
      (.value (global strict)) (.normal b,t) := by
  change Trace (.done true) h b t ↔ _
  rw [done_iff,←Objects.Deletion.apply_iff,Objects.Deletion.apply,Option.some.injEq,
      Prod.mk.injEq,Objects.Completion.normal.injEq]

def implicitProperty (name : String) (k : Key) (v : V) : Code Store Unit :=
  (resolve (context false name absent) [.object 0 false]).bind fun
  | .normal none => put absent 0 k v 1
  | _ => .blocked "not an unresolvable sloppy name"

def write (declared : Bool) (n : Nat) : Code Store Unit :=
  if declared then init absent 0 (key "x") (number n)
  else implicitProperty "x" (key "x") (number n)

theorem write_eq (declared n) :
    store (write declared n) blank = some (namedX declared n) := by
  cases declared with
  | true => exact initialized _ _
  | false =>
    have facts := GlobalTop.assignment false n
    rw [write,ite_eq_right (by decide),implicitProperty,store_bind,resolve_eq,facts.1.1]
    exact store_trace.mp (put_iff.mpr facts.1.2)

theorem guarded {W : Type} {a : Prop} [Decidable a] {k : Code W Unit} {s t : W} :
    store (require a k) s = some t ↔ a ∧ store k s = some t := by
  rw [←store_trace,←store_trace,Flow.VM.execution_iff,Flow.VM.execution_iff,require_iff]

theorem finished {W : Type} {a : Prop} [Decidable a] {s t : W} :
    store (require a (.done ())) s = some t ↔ a ∧ t = s := by
  rw [guarded]
  exact and_congr_right fun _ => (Option.some.injEq s t).to_iff.trans eq_comm

def erase (declared : Bool) (n expected : Nat) (answer : Bool) : Code Store Unit :=
  (write declared n).bind fun _ =>
    (read absent 0 (key "x") 1).bind fun actual =>
      require (actual = number expected ∧ n = expected) <|
      (Flow.OrdinaryAccess.remove 0 (key "x")).bind fun removed =>
        .read fun h =>
          require ((Objects.Deletion.enforce false (removed,h)).1 = .normal answer) (.done ())

theorem erase_iff {declared answer : Bool} {expected : Nat} :
    Trace (erase declared n expected answer) blank () t ↔
      n = expected ∧ answer = !declared ∧ t = (if declared then namedX declared n else blank) := by
  have facts := GlobalTop.assignment declared n
  have get := trace_iff.mp ((read_iff (i:=0)).mpr facts.2.1)
  have del := Objects.Deletion.remove_iff.mpr facts.2.2.1
  rw [Trace,store_trace,erase,store_prefix (write_eq ..),store_continue get,
    guarded,store_bind,TryDeleteComposition.remove_eq,del]
  dsimp only [Bind.bind,Option.bind]
  rw [store_read,facts.2.2.2.1,finished,Objects.Completion.normal.injEq]
  exact ⟨fun a => ⟨a.1.2,a.2.1.symm,a.2.2⟩,fun ⟨eq,ans,t⟩ => ⟨⟨congrArg number eq,eq⟩,ans.symm,t⟩⟩

end JsProof.Test262.GlobalTopComposition
