import Test262AsyncYieldStarLex

/-!
For large certificates a lexer checkpoint is a proof about a prefix for an arbitrary trailing byte sequence. The checked remainder must be byte-for-byte that same sequence. The lookahead and line-terminator flag cannot be reset at a boundary. Concatenation proves the original lexAll equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open AsyncEdge (bind_some)

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append (f := fun (b : UInt8) => Char.ofNat b.toNat)
    (l₁ := a.toByteArray.data.toList) (l₂ := b.toByteArray.data.toList)

def block : Nat → Bool → List Char → Option (Tokens × Bool × List Char)
  | 0,line,cs => some ([],line,cs)
  | _+1,_,[] => none
  | n+1,line,c :: cs => do
    let (part,more) ← extra line c cs
    let (ts,out,rest) ← block n part.after more
    return (part.emit line ts,out,rest)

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
      obtain ⟨⟨p,more⟩,hit,a⟩ := bind_some a
      obtain ⟨⟨front,_,_⟩,step,a⟩ := bind_some a
      cases a
      rw [Nat.succ_add,scan,hit]
      change (scan (n+m) p.after more >>= fun tail => some (p.emit line tail)) = _
      rw [ih step]
      cases p <;> rfl

theorem scan_extra {n : Nat} {line : Bool} {cs : List Char} {ts : Tokens}
    (done : scan n line cs = some ts) (k : Nat) : scan (k+n) line cs = some ts := by
  induction n generalizing line cs ts with
  | zero =>
    cases cs with
    | nil => cases done; cases k <;> rfl
    | cons _ _ => cases done
  | succ n ih =>
    cases cs with
    | nil => cases done; cases k <;> rfl
    | cons c cs =>
      rw [scan] at done
      obtain ⟨⟨p,more⟩,hit,done⟩ := bind_some done
      obtain ⟨front,step,done⟩ := bind_some done
      cases done
      rw [Nat.add_succ,scan,hit]
      change (scan (k+n) p.after more >>= fun tail => some (p.emit line tail)) = _
      rw [ih step]
      rfl

structure Piece where
  text : String
  ticks : Nat
  last : Bool
  tokens : Tokens
  deriving Lean.ToExpr

def Piece.Verified (a : Piece) (line : Bool) : Prop :=
  (fun cs => (decide (a.ticks ≤ (bytes a.text).length),
    block a.ticks line (bytes a.text ++ cs))) =
    (fun cs => (true,some (a.tokens,a.last,cs)))

theorem Piece.join {a : Piece} {line : Bool} {suffix : String} {tail : Tokens}
    (valid : a.Verified line)
    (rest : scan ((bytes suffix).length+1) a.last (bytes suffix) = some tail) :
    scan ((bytes (a.text ++ suffix)).length+1) line (bytes (a.text ++ suffix)) =
      some (a.tokens ++ tail) := by
  have checked := congrFun valid (bytes suffix)
  have size := of_decide_eq_true (congrArg Prod.fst checked)
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le size
  rw [bytes_append,List.length_append,eq,Nat.add_assoc,Nat.add_assoc]
  exact combine (congrArg Prod.snd checked) (scan_extra rest k)

theorem final_scan (line : Bool) : scan ((bytes "").length+1) line (bytes "") = some [] := rfl

theorem lexical {body text : String} {ts : Tokens} (eq : body = text)
    (complete : scan ((bytes text).length+1) false (bytes text) = some ts) :
    lexAll body = .ok ts := by
  rw [eq,lexAll]
  change (match scan _ _ _ with
    | some xs => Except.ok xs
    | none => _) = _
  rw [complete]

end JsProof.Test262.AsyncYieldStar
