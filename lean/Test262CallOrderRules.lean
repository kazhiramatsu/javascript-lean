import Test262CallOrderFrame

/-!
Argument order and short-circuit laws. Unbound reads and the first throwing call suppress an arbitrary suffix. The copy and sum laws keep the original heap and show both updates precede the third argument. Empty spread forwards zero arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallOrder
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect Collected)
open RelationOrder (Store State bind num)
open GeneratorMeta (unpack repack ascii)

def left (n : Nat) := [writes n,reads]
def right (n : Nat) := [reads,writes n]
def addition (n : Nat) := [writes n,single copy,single sum]
def xSet (n : Nat) := bind (start .third false) "x" (num n)
def ySet (n : Nat) := bind (xSet n) "y" (num n)
def text (s : Text) : V := .primitive (.text s)

theorem nextSees (n : Nat) :
    let h := start .blank false
    let t := bind h "x" (num n)
    Collected h [] (left n) (.normal [num n,num n],t) ∧
    invoke .blank h (left n) = some (.normal .undef,t) ∧
    RelationOrder.lookup t "x" = some (num n) :=
  ⟨.next (vs:=[num n]) rfl (.next (vs:=[num n]) rfl .done),rfl,rfl⟩

theorem firstMissing (strict : Bool) (rest : List (Argument State)) :
    let h := start .blank strict
    invoke .blank h (reads::rest) = some (RelationOrder.throwing h 17) ∧
    RelationOrder.lookup (RelationOrder.throwing h 17).2 "x" = none := by
  cases strict <;> exact ⟨rfl,rfl⟩

theorem firstThrow (strict : Bool) (x y : Text) (rest : List (Argument State)) :
    let h := functions strict x y
    Collected h [] [call "x"] (.throwValue (text x),h) ∧
    invoke .blank h (call "x"::rest) = some (.throwValue (text x),h) := by
  cases strict <;> exact ⟨.thrown rfl,rfl⟩

theorem copySees (n : Nat) :
    Collected (start .third false) [] [writes n,single copy] (.normal [num n,num n],ySet n) ∧
    RelationOrder.lookup (ySet n) "x" = some (num n) ∧
    RelationOrder.lookup (ySet n) "y" = some (num n) :=
  ⟨.next (vs:=[num n]) rfl (.next (vs:=[num n]) rfl .done),rfl,rfl⟩

theorem thirdReads {n : Nat} {v : Number}
    (added : Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat n) = some v) :
    invoke .third (start .third false) (addition n) =
      some (.normal (.primitive (.number v)),ySet n) := by
  have computed : sum (ySet n) = some (.normal (.primitive (.number v)),ySet n) := by
    change (do
      let r ← Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat n)
      pure (Completion.normal (Objects.Value.primitive (.number r)),ySet n)) = _
    rw [added]; rfl
  have final : single sum (ySet n) = some (.normal [.primitive (.number v)],ySet n) := by
    rw [single,computed]; rfl
  have more : Collected (ySet n) [num n,num n] [single sum] (.normal
      [num n,num n,.primitive (.number v)],ySet n) :=
    .next (vs:=[.primitive (.number v)]) final .done
  exact Objects.CallSequence.receiver (id:=functionId) (base:=.undef)
    (t:=start .third false) rfl (Objects.CallSequence.extend (copySees n).1 more) rfl rfl

theorem strictNoWrite (n : Nat) (b : Body) (rest : List (Argument State)) :
    let h := start b true
    invoke b h (writes n::rest) = some (RelationOrder.throwing h 17) := by
  cases b <;> rfl

theorem noExtra {h t} (done : spread h = some (.normal [],t))
    (resolved : target .emptySpread h = some (.normal ⟨.object functionId,.undef⟩,h)) :
    invoke .emptySpread h [spread] = some (.normal .undef,t) :=
  Objects.CallSequence.receiver (ops:=ops .emptySpread) resolved
    (vs:=[]) (.next (vs:=[]) done .done) rfl rfl

end JsProof.Test262.CallOrder
