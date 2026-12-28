import Test262RegExpEscapeParts

/-! A semicolon-terminated program prefix can be checked without
re-reading any later tokens. Each witness is a function equality
for the original parser at every remaining fuel and every suffix.
The name stack and assertion bit are carried across the boundary. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts
open RegExpModifierParts (tokens)
open RegExpEscape.Parser (rows)

structure Scope where
  names : List String
  seen : Bool

def beginScope : Scope := ⟨[],false⟩

def Scope.advance : Scope → Program → Scope
  | s,[] => s
  | s,.bind n _ :: tail => advance ⟨n :: s.names,s.seen⟩ tail
  | s,.same _ _ :: tail => advance ⟨s.names,true⟩ tail

def lead : Program → Option Program → Option Program
  | [],result => result
  | x :: xs,result => do return x :: (← lead xs result)

theorem lead_some (xs ys : Program) : lead xs (some ys) = some (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [lead,ih];rfl

def readRows (s : Scope) := rows s.names s.seen

structure Prefix (s : Scope) (b : Block) : Prop where
  room : decide (b.body.length ≤ b.source.tokens.length) = true
  exact : (fun k tail => readRows s (k + b.body.length) (b.source.tokens.map Lex.Token.kind ++ tail)) =
    (fun k tail => lead b.body (readRows (s.advance b.body) k tail))

inductive Parsed : Scope → List Block → Prop where
  | done {s : Scope} : s.seen = true → Parsed s []
  | next {s : Scope} {b : Block} : Prefix s b → Parsed (s.advance b.body) bs → Parsed s (b :: bs)

variable {s : Scope} {bs : List Block}

theorem Parsed.room (h : Parsed s bs) :
    (program bs).length ≤ (tokens (bs.map Block.source)).length := by
  induction h with
  | done => exact Nat.le_refl _
  | next part _ ih =>
    rw [program,List.map_cons,tokens,List.length_append,List.length_append]
    exact Nat.add_le_add (of_decide_eq_true part.room) ih

theorem Parsed.complete (h : Parsed s bs) (available : (program bs).length ≤ k) :
    readRows s k ((tokens (bs.map Block.source)).map Lex.Token.kind) = some (program bs) := by
  induction h generalizing k with
  | @done s seen =>
    change rows s.names s.seen k [] = some []
    rw [seen]
    cases k <;> rfl
  | @next bs s b part _ ih =>
    rw [program,List.length_append] at available
    have room := Nat.le_trans (Nat.le_add_right _ _) available
    have later : (program bs).length ≤ k - b.body.length := by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact available
    let tail := (tokens (bs.map Block.source)).map Lex.Token.kind
    have eq : readRows s (k - b.body.length + b.body.length)
          (b.source.tokens.map Lex.Token.kind ++ tail) =
        lead b.body (readRows (s.advance b.body) (k-b.body.length) tail) :=
      congrFun (congrFun part.exact _) _
    rw [Nat.sub_add_cancel room] at eq
    rw [List.map_cons,tokens,List.map_append,program,eq]
    unfold tail
    rw [ih later,lead_some]

theorem Parsed.whole (h : Parsed beginScope bs) :
    RegExpEscape.parse (tokens (bs.map Block.source)) = some (program bs) :=
  h.complete h.room

end JsProof.Test262.RegExpEscapeParts
