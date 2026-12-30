import ObjectLiteralCallbackSegment

/-! Compile the very small, pure callback language to GetSubstitution
templates. Escape dollars when a callback returns a literal. A sliced
value returned twice is evaluated once and interpolated around a '-'. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)

def literal : Text → Text
  | [] => []
  | c :: rest => if c = 36 then 36 :: 36 :: literal rest else c :: literal rest

def Piece.unit : Piece → Nat
  | .before => 96
  | .found => 38
  | .after => 39

def repeatPart (t : Text) (twice : Bool) : Text :=
  if twice then t ++ 45 :: t else t

def Body.template : Body → Text
  | .constant v => literal v
  | .slice p twice => repeatPart [36,p.unit] twice

def Body.eval (s q : Text) (i : Nat) : Body → Text
  | .constant v => v
  | .slice p twice => repeatPart (p.read s q i) twice

variable {s q : Text} {i : Nat}

theorem literal_exact (v : Text) : expand s q i (literal v) = v := by
  induction v with
  | nil => rfl
  | cons c rest ih =>
    rw [literal]
    cases Decidable.em (c = 36) with
    | inl yes =>
      subst c
      rw [ite_eq_left rfl]
      change 36 :: expand s q i (literal rest) = _
      rw [ih]
    | inr no => rw [ite_eq_right no,Replacement.expand_cons,ite_eq_right no,ih]

theorem piece_exact (p : Piece) :
    Replacement.reference s q i p.unit = p.value s q i := by cases p <;> rfl

theorem replacement_exact (b : Body) (room : s.length ≤ ArraySearch.limit)
    (hit : At s q i) :
    b.eval s q i = expand s q i b.template := by
  cases b with
  | constant v => exact (literal_exact v).symm
  | slice p twice =>
    rw [Body.eval,piece_read p room hit,Body.template]
    cases twice with
    | false =>
      change _ = Replacement.reference s q i p.unit ++ []
      rw [piece_exact,List.append_nil]
      rfl
    | true =>
      change _ = Replacement.reference s q i p.unit ++ 45 :: (Replacement.reference s q i p.unit ++ [])
      rw [piece_exact,List.append_nil]
      rfl

end JsProof.Objects.LiteralCallback
