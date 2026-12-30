import ObjectWebCallTarget
import ObjectForInCursor
import ObjectIteratorIndexedData

/-! Evaluate the first head of a for-in or for-of on [1] before
the LHS. No iteration is assumed for empty objects. Neither the key
nor the retrieved value is assigned if the target is a web call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.WebCallTarget
open Iteration
open Iteration.Indexed (number)

def array := Arrays.build (some 1) 1 [some (number 1)]

def world : Heap Unit := ⟨[{}, {prototype := some 0},array],()⟩

def first := Indexed.start world 2 .value

def prototype : Indexed.Layout := ⟨0,1⟩

theorem literal : Arrays.literal (some 1) [some (number 1)] = some array := rfl

theorem first_key :
    ForIn.Step world (ForIn.start 2)
      (.emit [48] ((ForIn.start 2).mark [48] [[108,101,110,103,116,104]])) :=
  ForIn.step_iff.mp rfl

theorem first_value :
    Indexed.Step (Indexed.plain prototype) first
      (Indexed.emit prototype (Indexed.advance first 0) (number 1) false) :=
  Indexed.step_iff.mp rfl

theorem yielded :
    let result := Indexed.emit prototype (Indexed.advance first 0) (number 1) false
    IteratorResult.Created world 0 (number 1) false result.1 result.2.heap :=
  (Indexed.emitted prototype (Indexed.advance first 0) (number 1) false).2

def Enters : Operator → Prop
  | .forIn => Arrays.literal (some 1) [some (number 1)] = some array ∧
      ∃ after, ForIn.Step world (ForIn.start 2) (.emit [48] after)
  | .forOf => Arrays.literal (some 1) [some (number 1)] = some array ∧
      ∃ result, Indexed.Step (Indexed.plain prototype) first result ∧
        IteratorResult.Created world 0 (number 1) false result.1 result.2.heap
  | _ => True

theorem enters (op : Operator) : Enters op := by
  cases op with
  | forIn => exact ⟨literal,_,first_key⟩
  | forOf => exact ⟨literal,_,first_value,yielded⟩
  | _ => exact True.intro

end JsProof.Objects.WebCallTarget
