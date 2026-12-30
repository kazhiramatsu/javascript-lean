import Test262IntlRoundInputLex

/-!
A line cut retains one byte of actual lookahead and is proved for every
possible suffix. A token spanning a line is never split. The full relation
uses the original fuel and the unmodified source bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open IntlLocaleCut (Piece continueAt)
open IntlRoundInput (Tokens next)
namespace Parts

theorem packed (a b : String) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append (f := fun (b : UInt8) => Char.ofNat b.toNat)
    (l₁ := a.toByteArray.data.toList) (l₂ := b.toByteArray.data.toList)

def pre (n : Nat) (line : Bool) (s : String) :=
  fun tail => IntlLocaleCut.run next n line (bytes s ++ '\n'::tail)

def post (line : Bool) (ts : Tokens) :=
  fun tail : List Char => some (⟨line,'\n'::tail,ts⟩ : Piece)

theorem newline (line : Bool) (cs : List Char) :
    next line '\n' cs = some (.space true,cs) := by rfl

def join (s rest : String) := s ++ ("\n" ++ rest)
def prepend (xs ys : Tokens) := xs ++ ys

theorem extend (n : Nat) (line : Bool) (s : String)
    (line' : Bool) (rest : String) (xs : Tokens) (fuel : Nat) (ys : Tokens)
    (proof : pre n line s = post line' xs)
    (done : IntlLocaleCut.complete next fuel true rest ys) :
    IntlLocaleCut.complete next (fuel+1+n) line (s ++ ("\n" ++ rest)) (xs ++ ys) := by
  have step := IntlLocaleCut.step next (newline line' (bytes rest))
    (fuel:=fuel) (ts:=ys) done
  unfold IntlLocaleCut.complete
  rw [packed,packed]
  exact continueAt next (p := ⟨line','\n'::bytes rest,xs⟩)
    (congrFun proof (bytes rest)) step

theorem confirm (s body : String) (out tokens : Tokens)
    (copy : body = s) (same : tokens = out)
    (le : decide (s.utf8ByteSize > 16384) = false)
    (steps : IntlLocaleCut.complete next (s.utf8ByteSize+1) false body tokens) :
    IntlRoundInput.lexAll s = .ok out := by
  cases copy
  cases same
  exact IntlLocaleCut.finish next _ _ le steps

end Parts
end JsProof.Test262.IntlRoundMatrix
