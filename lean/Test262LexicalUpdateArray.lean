import Test262LexicalUpdateInc
import Test262ForOfArraySteps
import Test262ForOfProtocol
import ObjectForInCursor

/-!
The first element read and the first enumeration step use the same three-slot ordinary array. Only the iterator branch performs GetMethod on return after the abrupt body. Both branches preserve the pending exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open ForOf.Lexical (num Atom)
open GeneratorMeta (ascii)

def slots (a b c : Nat) := [some (num a),some (num b),some (num c)]

def array (a b c : Nat) := Objects.Arrays.build (some 1) 3 (slots a b c)

theorem literal (a b c : Nat) :
    ForOf.Sparse.Literal (slots a b c) (array a b c) :=
  ForOf.Sparse.build (by change 3 ≤ Objects.Arrays.maxLength;decide)

def current : Objects.ForIn.Cursor :=
  {base := some 0,seen := [[48]],todo := some [[49],[50],ascii "length"]}

theorem first_key (a b c : Nat) :
    Objects.ForIn.Step (ForOf.Sparse.realm (array a b c)) (Objects.ForIn.start 0)
      (.emit [48] current) :=
  Objects.ForIn.step_iff.mp rfl

theorem first_value (a b c : Nat) :
    ForOf.Sparse.Pull .direct (array a b c) 0
      (.value (num a),ForOf.Sparse.realm (array a b c)) :=
  ForOf.Sparse.step_iff.mp rfl

def key (a b c : Nat) : Option Atom := do
  let o ← Objects.Arrays.literal (some 1) (slots a b c)
  let .emit name _ ← Objects.ForIn.step (ForOf.Sparse.realm o) (Objects.ForIn.start 0) | none
  pure (.primitive (.text name))

def item (a b c : Nat) : Option Atom := do
  let o ← Objects.Arrays.literal (some 1) (slots a b c)
  let (.value v,_) ← ForOf.Sparse.step .direct o 0 | none
  pure v

theorem distinct_operands (a b c : Nat) :
    key a b c = some (.primitive (.text [48])) ∧ item a b c = some (num a) :=
  ⟨GeneratorMeta.repack (literal a b c) (GeneratorMeta.repack (first_key a b c).run rfl),
    GeneratorMeta.repack (literal a b c) (GeneratorMeta.repack (first_value a b c).computes rfl)⟩

/-- Projection to the key return. The receiver, %ArrayIteratorPrototype%,
%IteratorPrototype% and %Object.prototype% all lack that key. -/
def iterator : Objects.Heap Unit :=
  ⟨[{prototype := some 1},{prototype := some 2},{prototype := some 3},{}],()⟩

def noCall : Objects.Calls Unit := fun _ _ _ s => (.typeError,s)

theorem no_return :
    Objects.Get noCall iterator 0 (.string (ascii "return")) (.object 0) 4
      (.normal .undef,iterator) :=
  ⟨none,.parent rfl rfl rfl (.parent rfl rfl rfl (.parent rfl rfl rfl
    (.missing rfl rfl rfl))),.absent⟩

structure Counts where
  lookups : Nat := 0
  calls : Nat := 0
  deriving DecidableEq

def cleanup (m : ForOf.ReturnMethod) : ForOf.Cleanup Counts :=
  ⟨fun s => (m,{s with lookups := s.lookups+1}),
   fun s => (.object,{s with calls := s.calls+1})⟩

def finish (iterate : Bool) (pending : ForOf.Exit) (s : Counts) :
    Option (ForOf.Exit × Counts) := do
  if iterate then
    let (.normal (.primitive .undef),_) ←
      Objects.get noCall iterator 0 (.string (ascii "return")) (.object 0) 4 | none
    pure ((cleanup .absent).close pending s)
  else pure (pending,s)

theorem no_close (pending : ForOf.Exit) (s : Counts) :
    finish false pending s = some (pending,s) := rfl

theorem iterator_close (pending : ForOf.Exit) (s : Counts) :
    finish true pending s = some (pending,{s with lookups := s.lookups+1}) :=
  GeneratorMeta.repack (Objects.get_iff.mp no_return) rfl

end JsProof.Test262.LexicalUpdate
