import Test262FunctionAliasLex

/-!
Check a partition of the source against the unchanged FunctionAlias
scanner. Each internal boundary may consume one LF. All other bytes
must be preserved, with identical tokens and line flags, for any suffix.
The reference lexer still binds the final source-level judgment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.FunctionAlias.Chunk
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (unpack repack)

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append (f := fun (b : UInt8) => Char.ofNat b.toNat)
    (l₁ := a.toByteArray.data.toList) (l₂ := b.toByteArray.data.toList)


theorem blank_piece (line : Bool) (cs : List Char) :
    piece line ' ' cs = some (.space line,cs) := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    by_cases dot : d = '.'
    · subst d
      cases ds with
      | nil => rfl
      | cons a tail => cases tail <;> rfl
    · rw [piece.eq_2]
      · rfl
      · intro a b more e; cases e; exact dot rfl

theorem newline_piece (line : Bool) (cs : List Char) :
    piece line '\n' cs = some (.space true,cs) := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    by_cases dot : d = '.'
    · subst d
      cases ds with
      | nil => rfl
      | cons a tail => cases tail <;> rfl
    · rw [piece.eq_2]
      · rfl
      · intro a b more e; cases e; exact dot rfl

def block : Nat → Bool → List Char → Option (Tokens × Bool × List Char)
  | 0,line,cs => some ([],line,cs)
  | _+1,_,[] => none
  | n+1,line,c::cs =>
    if c = ' ' then block n line cs else do
      let (part,more) ← piece line c cs
      let (ts,out,rest) ← block n part.after more
      pure (part.emit line ts,out,rest)

theorem combine {n m : Nat} {line out : Bool} {cs rest : List Char} {ts us : Tokens}
    (a : block n line cs = some (ts,out,rest))
    (b : scan m out rest = some us) : scan (n+m) line cs = some (ts ++ us) := by
  induction n generalizing line cs ts with
  | zero =>
    cases a
    rw [Nat.zero_add,List.nil_append]
    exact b
  | succ n ih =>
    cases cs with
    | nil => cases a
    | cons c cs =>
      rw [block] at a
      rw [Nat.succ_add,scan]
      by_cases blank : c = ' '
      · subst c
        rw [ite_eq_left rfl] at a
        exact repack (blank_piece line cs) (repack (ih a) rfl)
      · rw [ite_eq_right blank] at a
        obtain ⟨⟨p,more⟩,hit,a⟩ := unpack a
        obtain ⟨⟨front,_,_⟩,step,a⟩ := unpack a
        cases a
        refine repack hit (repack (ih step) ?_)
        cases p <;> rfl

theorem scan_extra {n : Nat} {line : Bool} {cs : List Char} {ts : Tokens}
    (done : scan n line cs = some ts) (k : Nat) : scan (k+n) line cs = some ts := by
  induction n generalizing line cs ts with
  | zero =>
    cases done
  | succ n ih =>
    cases cs with
    | nil => cases done; cases k <;> rfl
    | cons c cs =>
      rw [scan] at done
      obtain ⟨⟨p,more⟩,hit,done⟩ := unpack done
      obtain ⟨front,step,done⟩ := unpack done
      cases done
      rw [Nat.add_succ,scan,hit]
      change (scan (k+n) p.after more >>= fun tail => some (p.emit line tail)) = _
      rw [ih step]
      rfl


structure Piece where
  text : String
  ticks : Nat
  out : Bool
  tokens : Tokens
  lf : Bool
  deriving Lean.ToExpr

def Piece.next (a : Piece) := if a.lf then true else a.out

def Piece.feed (a : Piece) (cs : List Char) := if a.lf then '\n' :: cs else cs

def Piece.gap (a : Piece) (suffix : String) :=
  if a.lf then "\n" ++ suffix else suffix

def Piece.before (a : Piece) (suffix : String) := a.text ++ a.gap suffix

def Scanned (line : Bool) (text : String) (ts : Tokens) :=
  scan ((bytes text).length+1) line (bytes text) = some ts

/-- Suffix independence holds even if the next line contains further
lookahead. With no LF delimiter it holds for an arbitrary continuation. -/
def Piece.Verified (a : Piece) (line : Bool) : Prop :=
  (fun cs => (decide (a.ticks ≤ (bytes a.text).length),
    block a.ticks line (bytes a.text ++ a.feed cs))) =
    (fun cs => (true,some (a.tokens,a.out,a.feed cs)))

def Piece.Finished (a : Piece) (line : Bool) : Prop :=
  (decide (a.ticks ≤ (bytes a.text).length),block a.ticks line (bytes a.text)) =
    (true,some (a.tokens,a.out,[]))

theorem Piece.boundary {a : Piece} {suffix : String} {tail : Tokens}
    (rest : Scanned a.next suffix tail) :
    bytes (a.gap suffix) = a.feed (bytes suffix) ∧ Scanned a.out (a.gap suffix) tail := by
  unfold next at rest
  unfold gap feed
  cases h : a.lf with
  | false => exact ⟨rfl,by rw [h] at rest; exact rest⟩
  | true =>
    rw [h] at rest
    refine ⟨rfl,?_⟩
    change scan ((bytes suffix).length+1+1) a.out ('\n' :: bytes suffix) = _
    rw [scan]
    exact repack (newline_piece a.out _) (repack rest rfl)

theorem Piece.join {a : Piece} {line : Bool} {suffix : String} {tail : Tokens}
    (valid : a.Verified line) (rest : Scanned a.next suffix tail) :
    Scanned line (a.before suffix) (a.tokens ++ tail) := by
  have checked := congrFun valid (bytes suffix)
  have size := of_decide_eq_true (congrArg Prod.fst checked)
  obtain ⟨eq,scanned⟩ := boundary rest
  have part := congrArg Prod.snd checked
  change block _ _ (_ ++ a.feed _) = some (_,_,a.feed _) at part
  rw [← eq] at part
  obtain ⟨k,steps⟩ := Nat.exists_eq_add_of_le size
  unfold Scanned before
  rw [bytes_append,List.length_append,steps,Nat.add_assoc,Nat.add_assoc]
  exact combine part (scan_extra scanned k)

theorem Piece.endOfInput {a : Piece} {line : Bool}
    (valid : a.Finished line) : Scanned line a.text a.tokens := by
  have size := of_decide_eq_true (congrArg Prod.fst valid)
  obtain ⟨k,steps⟩ := Nat.exists_eq_add_of_le size
  have part : block _ _ _ = some (a.tokens,a.out,[]) := congrArg Prod.snd valid
  unfold Scanned
  rw [steps,Nat.add_assoc,← List.append_nil a.tokens]
  exact combine part (show scan (k+1) a.out [] = some [] from rfl)

theorem lexical {body : String} {ts : Tokens} (ok : Scanned false body ts) :
    lex body = .ok ts := by
  unfold Scanned at ok
  rw [lex]
  change (match scan _ _ _ with
    | some xs => Except.ok xs
    | none => _) = _
  rw [ok]

end JsProof.Test262.FunctionAlias.Chunk
