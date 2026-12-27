import Test262DynamicArgumentAdvance
import Test262DynamicArgumentRead

/-!
Pair each request with a distinct graph entry in the order it executes. Subsequent specifier evaluation sees the complete state left by its predecessor. The relation exposes individual requests at any index. Extra graph entries, missing modules and unmatched observer steps all stop the reader from issuing a certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Objects.Assign (bind_some_iff)

def execute (caller : String) (strict : Bool) (s : Context) :
    List Segment → List Modules.File → Option Context
  | [],[] => some s
  | seg :: rest,dep :: deps => do
    let after ← advance caller strict s seg dep
    execute caller strict after rest deps
  | _,_ => none

inductive Executes (caller : String) (strict : Bool) :
    Context → List Segment → List Modules.File → Context → Prop where
  | stop : Executes caller strict s [] [] s
  | step : advance caller strict s seg dep = some after →
      Checked caller strict s seg dep witness after →
      Executes caller strict after rest deps last →
      Executes caller strict s (seg :: rest) (dep :: deps) last

theorem executes_iff {caller strict s segments deps last} :
    execute caller strict s segments deps = some last ↔
      Executes caller strict s segments deps last := by
  constructor
  · intro ok
    induction segments generalizing s deps with
    | nil =>
      cases deps with
      | cons => cases ok
      | nil => cases ok; exact .stop
    | cons seg rest ih =>
      cases deps with
      | nil => cases ok
      | cons dep deps =>
        rw [execute] at ok
        obtain ⟨_,run,tail⟩ := bind_some_iff.mp ok
        obtain ⟨_,witness⟩ := advance_sound run
        exact .step run witness (ih tail)
  · intro h
    induction h with
    | stop => rfl
    | step run _ _ ih =>
      rw [execute]
      exact bind_some_iff.mpr ⟨_,run,ih⟩

theorem Executes.deterministic {caller strict s code deps a b}
    (x : Executes caller strict s code deps a) (y : Executes caller strict s code deps b) : a = b :=
  Option.some.inj ((executes_iff.mpr x).symm.trans (executes_iff.mpr y))

theorem Executes.count {caller strict s code deps last} (x : Executes caller strict s code deps last) :
    code.length = deps.length := by
  induction x with
  | stop => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

def item {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,i+1 => item xs i

theorem Executes.at_index {caller strict s code deps last i seg}
    (x : Executes caller strict s code deps last) (atIndex : item code i = some seg) :
    ∃ before dep witness after, item deps i = some dep ∧
      Checked caller strict before seg dep witness after := by
  induction x generalizing i with
  | stop => cases atIndex
  | step _ verified _ ih =>
    cases i with
    | zero =>
      cases atIndex
      exact ⟨_,_,_,_,rfl,verified⟩
    | succ i => exact ih atIndex

theorem Executes.first {caller strict s seg code dep deps last}
    (x : Executes caller strict s (seg :: code) (dep :: deps) last) :
    ∃ witness after, Checked caller strict s seg dep witness after ∧
      Executes caller strict after code deps last := by
  cases x with
  | step _ result next => exact ⟨_,_,result,next⟩

end JsProof.Test262.DynamicArgument
