import Test262IdentifierPropsLex

/-!
LF-delimited pieces are checked against the original scanner for all
possible following bytes. The proof composes the same lexer steps
and the same byte-derived budget used by the unpartitioned Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Test262.Runtime (Tokens Input)
open Objects.Assign (bind_some_iff)

namespace Parts
def slice : Nat → Bool → Input → Option (Tokens × Bool × Input)
  | 0,b,cs => some ([],b,cs)
  | _+1,_,[] => none
  | n+1,b,c::cs => do
    let (p,tail) ← step b c cs
    let (ts,out,rest) ← slice n p.after tail
    return (p.emit b ts,out,rest)

theorem append {n m : Nat} {line out : Bool} {cs rest : Input} {ts us : Tokens}
    (a : slice n line cs = some (ts,out,rest))
    (b : scan m out rest = some us) : scan (n+m) line cs = some (ts ++ us) := by
  induction n generalizing line cs ts with
  | zero => cases a;rw [Nat.zero_add,List.nil_append];exact b
  | succ n ih =>
    cases cs with
    | nil => cases a
    | cons c cs =>
      obtain ⟨⟨p,more⟩,hit,a⟩ := bind_some_iff.mp a
      obtain ⟨⟨front,_,_⟩,read,a⟩ := bind_some_iff.mp a
      cases a
      rw [Nat.succ_add,scan]
      refine bind_some_iff.mpr ⟨_,hit,bind_some_iff.mpr ⟨_,ih read,?_⟩⟩
      cases p <;> rfl

theorem more {n : Nat} {line : Bool} {cs : Input} {ts : Tokens}
    (done : scan n line cs = some ts) (k : Nat) : scan (k+n) line cs = some ts := by
  induction n generalizing line cs ts with
  | zero => cases done
  | succ n ih =>
    cases cs with
    | nil => cases done;cases k <;> rfl
    | cons c cs =>
      obtain ⟨⟨p,tail⟩,hit,done⟩ := bind_some_iff.mp done
      obtain ⟨front,read,done⟩ := bind_some_iff.mp done
      cases done
      rw [Nat.add_succ,scan]
      exact bind_some_iff.mpr ⟨_,hit,bind_some_iff.mpr ⟨_,ih read,rfl⟩⟩

structure Segment where
  text : String
  ticks : Nat
  tokens : Tokens
  last : Bool
  deriving Lean.ToExpr

def Segment.pre (line : Bool) (s : Segment) := fun tail =>
  (decide (s.ticks ≤ (bytes s.text).length),slice s.ticks line (bytes s.text ++ ('\n'::tail)))

def Segment.post (s : Segment) := fun tail : Input =>
  (true,some (s.tokens,s.last,'\n'::tail))

def Whole (line : Bool) (src : String) (ts : Tokens) :=
  scan ((bytes src).length+1) line (bytes src) = some ts

structure Source (line : Bool) where
  body : String
  tokens : Tokens
  checked : Whole line body tokens

def pack (line : Bool) (src : String) :=
  scan ((bytes src).length+1) line (bytes src)

def output (ts : Tokens) := some ts

def last (line : Bool) (text : String) (ts : Tokens)
    (ok : pack line text = output ts) : Source line :=
  ⟨text,ts,ok⟩

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append (f := fun (b : UInt8) => Char.ofNat b.toNat)
    (l₁ := a.toByteArray.data.toList) (l₂ := b.toByteArray.data.toList)

theorem newline (line : Bool) (cs : Input) :
    step line '\n' cs = some (.space true,cs) := by
  cases cs <;> rfl

theorem combined {a : Segment} {b : Source true} {line : Bool}
    (valid : Segment.pre line a = a.post) :
    Whole line (a.text ++ ("\n" ++ b.body)) (a.tokens ++ b.tokens) := by
  have supplied := congrFun valid (bytes b.body)
  have bound := of_decide_eq_true (congrArg Prod.fst supplied)
  have chunk : slice a.ticks line (bytes a.text ++ bytes ("\n" ++ b.body)) =
      some (a.tokens,a.last,bytes ("\n" ++ b.body)) := congrArg Prod.snd supplied
  have suffix : Whole a.last ("\n" ++ b.body) b.tokens := by
    change scan ((bytes b.body).length+1+1) _ ('\n' :: bytes b.body) = _
    rw [scan]
    exact bind_some_iff.mpr ⟨_,newline _ _,bind_some_iff.mpr ⟨_,b.checked,rfl⟩⟩
  obtain ⟨k,steps⟩ := Nat.exists_eq_add_of_le bound
  unfold Whole
  rw [bytes_append,List.length_append,steps,Nat.add_assoc,Nat.add_assoc]
  exact append chunk (more suffix k)

def join (line : Bool) (s : Segment) (ok : Segment.pre line s = s.post)
    (b : Source true) : Source line :=
  ⟨_,_,combined (b:=b) ok⟩

theorem lexed (s : Source false) : lex s.body = .ok s.tokens := by
  have scanned := s.checked
  unfold Whole at scanned
  rw [lex,scanned]
end Parts

end JsProof.Test262.IdentifierProps
