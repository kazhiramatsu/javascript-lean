import Test262SmCompileRealm
import ObjectDynamicFunction

/-!
Dynamic source preparation, the host permission gate, body parsing and the first getter read. The continuation abstracts all work after obtaining the prototype value. A rejected body never reaches that continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCompile
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open Objects.Reflection
open JsProof.Objects.DynamicFunction (Source Prepared prepare prepare_iff)

def argument : JsProof.Objects.DynamicFunction.Action World V V V :=
  fun h x => some (.ok x,h)

def convert : JsProof.Objects.DynamicFunction.Action World V V Text := fun h v => do
  let .primitive (.text s) := v | none
  pure (.ok s,h)

theorem preparation (h s) :
    Prepared argument convert h [bodyValue s] (.ok ⟨[],s⟩,h) :=
  prepare_iff.mp rfl

inductive Grammar where
  | body | gen | asynchronous | asynchronousGen
  deriving DecidableEq, Repr

def grammar : Kind → Grammar
  | .ordinary => .body
  | .generator => .gen
  | .asyncFunction => .asynchronous
  | .asyncGenerator => .asynchronousGen

def wrapped (s : Text) : Text := 10::(s ++ [10])

/-- No goal in this fragment admits U+0040 at its first nontrivia position
under edition 16. A sole pair of line terminators yields an empty body. -/
def inspectBody (_goal : Grammar) : Text → Option Bool
  | 10::64::_ => some false
  | [10,10] => some true
  | _ => none

inductive Body (g : Grammar) : Text → Bool → Prop where
  | token (tail : Text) : Body g (10::64::tail) false
  | empty : Body g [10,10] true

theorem inspect_iff : inspectBody g s = some b ↔ Body g s b := by
  constructor
  · intro ok
    unfold inspectBody at ok;split at ok
    · cases ok;exact .token _
    · cases ok;exact .empty
    · cases ok
  · intro ok;cases ok <;> rfl

def throwNative (h : World) (proto : ObjectId) : Outcome TryCatch.State ObjectId :=
  let (e,t) := h.allocate {prototype := some proto}
  (.throwValue (.object e),t)

abbrev Resume := World → Kind → V → Option (Outcome TryCatch.State ObjectId)

def finish (permit : Bool) (which : Kind) (resume : Resume)
    (h : World) (newTarget : Nat) (src : Source) : Option (Outcome TryCatch.State ObjectId) := do
  if !permit then return throwNative h 7
  guard src.parameters.isEmpty
  if !(← inspectBody (grammar which) (wrapped src.body)) then return throwNative h 13
  let (read,t) ← get hooks.call h newTarget (key "prototype") (.object newTarget) 1
  match read with
  | .normal v => resume t which v
  | .typeError => some (.typeError,t)
  | .throwValue e => some (.throwValue e,t)

def build (permit : Bool) (which : Kind) (resume : Resume) : BoundForward.Build TryCatch.State :=
  fun h i xs n => do
    guard (i == ctor && n == bound)
    let (.ok src,t) ← prepare argument convert h xs | none
    finish permit which resume t n src

def reflect (permit : Bool) (f : Kind) (s : Text) (resume : Resume) :=
  Construct.run enabled ops 1 (build permit f resume) (ready f s)
    (.object ctor) (.object args) (some (.object bound))

def project (out : Outcome TryCatch.State ObjectId) : Outcome TryCatch.State V :=
  out.map JsProof.Objects.Value.object

theorem sequence (permit f s resume) :
    reflect permit f s resume =
      (finish permit f resume (ready f s) bound ⟨[],s⟩).map project :=
  Construct.collected (list f s).1 (list f s).2 (build permit f resume)

theorem host_first (f s resume) :
    reflect false f s resume = some (project (throwNative (ready f s) 7)) := by
  rw [sequence];rfl

theorem syntax_before_read (f : Kind) (tail : Text) (resume : Resume) :
    reflect true f (64::tail) resume =
      some (project (throwNative (ready f (64::tail)) 13)) := by
  rw [sequence];rfl

theorem valid_reads (f : Kind) (resume : Resume) :
    reflect true f [] resume =
      (resume (mark (ready f [])) f (.primitive .null)).map project := by
  rw [sequence]
  cases f <;> rfl

theorem first_unit (tail : Text) : Body (grammar f) (wrapped (64::tail)) false := .token _

theorem caller_independent (f : Kind) (tail : Text) (left right : Resume) :
    reflect true f (64::tail) left = reflect true f (64::tail) right := by
  rw [syntax_before_read,syntax_before_read]

end JsProof.Test262.SmCompile
